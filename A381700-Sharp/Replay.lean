import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-!
With no arguments, replay every non-native logical module from a
base containing only Init and the original direct Mathlib dependencies.
Six compiler-generated recursion companions must be absent from
the logical dependency closure.

In --all and --sample modes the compiled native case modules (and
their dependency SharpCheck) are imported. The audit checks their
declaration bodies against the object files, rejects local axioms and
checks the combined axiom closure. The other modules, including the
assembly in --all mode, are replayed. Importing a native case neither
reruns the native computation nor removes its compiler trust.
-/
open Lean

def logicalModules : Array Name := #[
  `A381700, `SharpCheck, `SharpExamples, `SharpFamily, `SharpPattern,
  `SharpBits, `SharpRow, `SharpSemantics, `SharpSearch, `SharpResult
]

def companions : Array Name := #[
  `A381700.Sharp.fill._unsafe_rec, `A381700.Sharp.visit._unsafe_rec,
  `A381700.Sharp.finish._unsafe_rec, `A381700.Sharp.sameCarry._unsafe_rec,
  `A381700.Sharp.ordinary._unsafe_rec, `A381700.Sharp.copies._unsafe_rec
]

def suffixModule (n : Nat) : Name :=
  let s := if n < 10 then s!"S00{n}" else if n < 100 then s!"S0{n}" else s!"S{n}"
  Name.str `Suffix s

def localFile (m : Name) : System.FilePath :=
  if m == `A381700 then ".lake/build/lib/lean/A381700.olean" else
    System.FilePath.mk "lean" / (m.toString.replace "." "/" ++ ".olean")

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--all"] || args == ["--sample"] do
    throw <| IO.userError "usage: lake env lean -j1 --run Replay.lean [--all|--sample]"
  initSearchPath (← findSysroot)
  let mut mods := logicalModules
  if args == ["--all"] then
    for i in [1:1000] do
      if i%10 != 0 then mods := mods.push (suffixModule i)
    mods := mods ++ #[`AllSuffixes, `A381700Sharp]
  else if args == ["--sample"] then mods := mods.push (suffixModule 587)
  let mut ext : Array Name := #[`Init]
  let mut inputs : Array (Name × ModuleData) := #[]
  let mut loaded : NameSet := {}
  for m in mods do
    let (data,_) ← readModuleData (localFile m)
    if data.isModule || data.constants.isEmpty ||
        data.constNames != data.constants.map (·.name) then
      throw <| IO.userError s!"unexpected module data {m}"
    for imp in data.imports do
      if !loaded.contains imp.module then
        unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
          throw <| IO.userError s!"unlisted dependency {imp.module} of {m}"
        unless ext.contains imp.module do ext := ext.push imp.module
    inputs := inputs.push (m,data)
    loaded := loaded.insert m
  IO.println s!"Lean {versionString}. Auditing {mods.size} local modules"
  IO.println s!"Direct external dependencies {ext}"
  let nativeImports := mods.filter (fun m => (`Suffix).isPrefixOf m)
  let imported := fun m => !nativeImports.isEmpty && (m == `SharpCheck || (`Suffix).isPrefixOf m)
  let mut env ← importModules ((ext ++ nativeImports).map fun m => {module := m}) {} (trustLevel := 0)
  for m in env.header.modules do
    if loaded.contains m.module && !imported m.module then
      throw <| IO.userError s!"unexpected base module {m.module}"
  let mut importedCount := 0
  let mut replayedCount := 0
  let mut names : Array Name := #[]
  let mut totalTh := 0
  let mut excluded := 0
  let mut suffixes := 0
  for (m,data) in inputs do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if (m == `SharpCheck || m == `SharpFamily) && ci.isPartial && companions.contains ci.name then
        excluded := excluded + 1
        continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"local axiom or unsafe/partial declaration {ci.name}"
      if (env.contains ci.name != imported m) || batch.contains ci.name then
        throw <| IO.userError s!"duplicate {ci.name}"
      batch := batch.insert ci.name ci
      if let .thmInfo _ := ci then totalTh := totalTh + 1
    if imported m then
      importedCount := importedCount + 1
      if (`Suffix).isPrefixOf m then
        unless batch.size == 3 && data.constants.any (fun c =>
            c.getUsedConstantsAsSet.contains `Lean.ofReduceBool) do
          throw <| IO.userError s!"unexpected native declaration structure {m}"
    else
      env ← Environment.replay batch env
      replayedCount := replayedCount + 1
    for ci in data.constants do
      if !batch.contains ci.name then continue
      let some seen := env.checked.get.find? ci.name |
        throw <| IO.userError s!"missing replayed declaration {ci.name}"
      unless ci.type == seen.type && ci.value? true == seen.value? true do
        throw <| IO.userError s!"changed type or body {ci.name}"
      names := names.push ci.name
    if (`Suffix).isPrefixOf m then suffixes := suffixes + 1
    else IO.println s!"{m}   {batch.size} declarations"
  unless excluded == companions.size do throw <| IO.userError "unexpected companion count"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for c in companions do
    if (nativeImports.isEmpty && env.contains c) || state.visited.contains c then
      throw <| IO.userError s!"logical dependency on executable-only companion {c}"
  let permitted := #[`propext, `Classical.choice, `Quot.sound] ++
    (if args == [] then #[] else #[`Lean.ofReduceBool, `Lean.trustCompiler])
  for a in state.axioms do
    unless permitted.contains a do throw <| IO.userError s!"unexpected axiom dependency {a}"
  if args == ["--all"] then
    unless suffixes == 900 && env.contains `A381700.Sharp.optimal &&
        env.contains `A381700.Sharp.maximum && env.contains `A381700.Sharp.first_equality &&
        env.contains `A381700.Sharp.equality_cases do throw <| IO.userError "incomplete proof"
  IO.println s!"Imported local modules {importedCount}. Replayed modules {replayedCount}"
  IO.println s!"Suffix modules {suffixes}. Excluded compiler companions {excluded}"
  IO.println s!"Axioms reached {state.axioms}"
  IO.println s!"PASS. {names.size} logical declarations, {totalTh} theorems"
