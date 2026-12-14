import Lean.Replay
import Lean.Util.Path
import Lean.Util.CollectAxioms

/-!
# Replay the local mathematics through the Lean 4.24.0 kernel

Run after a project build, from the package root:

    lake env lean -j1 --run verification/Replay.lean

Pass `--all` as a program argument after the filename to include A381700.
The listed project files have ordinary (non-`module`) .olean format.
Read them as data only. The starting environment imports only Lean's Init
and the explicitly required Mathlib files. These external dependencies
are trusted. No project module is imported into that environment.

Lean.Environment.replay calls addDeclCore for definitions and theorem
proofs and checks generated eliminators and constructors against their
inductive declarations. Reject any project axiom or unsafe/partial
declaration before replay, except for Lean's automatically generated
partial executable companion of the structurally recursive receivers
definition. This companion is omitted from the kernel environment
and confirmed absent from the proof dependency closure. Check the closure of axiom dependencies using
Lean's own CollectAxioms visitor on the replayed kernel environment.
-/
open Lean

def project : Array Name := #[
  `A390875, `A396967, `ExtraChecks,
  `A401663, `SideCount, `Angles, `Polar, `Cells, `Faces, `Plane,
  `BlockDef, `Blocks, `Flip, `Neighbors, `Census, `ArcDef,
  `CutGeometry, `Crossing, `Pieces, `Edge, `Origin, `PlanarCounts, `Borders, `Exterior, `Intersections, `SmallRows
]

def declKind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--all"] do
    throw <| IO.userError "usage: lake env lean -j1 --run verification/Replay.lean [--all]"
  initSearchPath (← findSysroot)
  IO.println s!"Lean {versionString} | Lean.Environment.replay"
  let mods := if args == [] then project else project.push `A381700
  let mut ext : Array Name := #[`Init]
  let mut inputs : Array (Name × ModuleData) := #[]
  for m in mods do
    let f := System.FilePath.mk ".lake/build/lib/lean" / (m.toString ++ ".olean")
    let (data, _) ← readModuleData f
    if data.isModule || data.constants.isEmpty then
      throw <| IO.userError s!"unexpected or empty object file {f}"
    unless data.constNames == data.constants.map (·.name) do
      throw <| IO.userError s!"name mismatch in {f}"
    for imp in data.imports do
      if mods.contains imp.module then
        unless inputs.any (·.1 == imp.module) do
          throw <| IO.userError s!"put {imp.module} before {m}"
      else
        unless imp.module == `Init || (`Mathlib).isPrefixOf imp.module do
          throw <| IO.userError s!"unlisted dependency {imp.module} of {m}"
        unless ext.contains imp.module do ext := ext.push imp.module
    inputs := inputs.push (m, data)
  IO.println s!"External direct dependencies: {ext}"
  let mut env ← importModules (ext.map fun m => {module := m}) {} (trustLevel := 0)
  for m in mods do
    if env.header.modules.any (·.module == m) then
      throw <| IO.userError s!"base environment already contains project module {m}"
  IO.println s!"Base environment: {env.header.modules.size} external modules, no project modules"
  let exeOnly := `OpenMath.Triangle.receivers._unsafe_rec
  let mut total := 0
  let mut theorems := 0
  let mut names := #[]
  for (m,data) in inputs do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut th := 0
    for ci in data.constants do
      if ci.name == exeOnly && ci.isPartial && m == `ExtraChecks then
        IO.println s!"excluded executable-only companion: {ci.name}"
        continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"project axiom, unsafe or partial declaration {ci.name} in {m}"
      if env.contains ci.name || batch.contains ci.name then
        throw <| IO.userError s!"duplicate declaration {ci.name} in {m}"
      batch := batch.insert ci.name ci
      if let .thmInfo _ := ci then th := th + 1
    env ← Environment.replay batch env
    for ci in data.constants do
      if !batch.contains ci.name then continue
      let some seen := env.checked.get.find? ci.name
        | throw <| IO.userError s!"missing declaration after replay: {ci.name}"
      unless ci.type == seen.type && ci.value? true == seen.value? true do
        throw <| IO.userError s!"type or body changed on replay: {ci.name}"
      IO.println s!"checked\t{m}\t{declKind ci}\t{ci.name}"
      names := names.push ci.name
    total := total + batch.size
    theorems := theorems + th
    IO.println s!"module\t{m}\t{batch.size} declarations\t{th} theorems"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  if env.contains exeOnly || state.visited.contains exeOnly then
    throw <| IO.userError "executable companion used by the logical environment"
  IO.println s!"Axioms reached from all replayed declarations: {state.axioms}"
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"unexpected axiom dependency {a}"
  IO.println s!"PASS: {mods.size} local modules, {total} declarations, {theorems} theorems"
