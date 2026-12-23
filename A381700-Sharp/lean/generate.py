"""Generate one independent Lean theorem per three-digit suffix.

The combined theorem is a quantified statement; Lean checks the assembly
of all 900 cases too. Only the finite calls use native_decide.
"""
from pathlib import Path


def write_if_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


proofs = Path("Suffix")
proofs.mkdir(exist_ok=True)
imports = []
names = {}
for n in range(1, 1000):
    if n % 10 == 0:
        continue
    d, t, h = n % 10, n // 10 % 10, n // 100
    name = f"verified{n:03}"
    names[d, t, h] = name
    module = f"S{n:03}"
    imports.append(f"import Suffix.{module}")
    write_if_changed(proofs / (module + ".lean"),
        f"""import SharpCheck
namespace A381700.Sharp

theorem {name} : shard {d} {t} {h} = true := by native_decide

end A381700.Sharp
""")
with open("AllSuffixes.lean", "w") as f:
    print(*imports, sep="\n", file=f)
    print("""
namespace A381700.Sharp

private theorem ten (P : Nat → Prop)
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4)
    (a5 : P 5) (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) :
    ∀ n, n < 10 → P n := by
  intro n hn
  iterate 10
    cases n
    · assumption
    rename_i n
  omega
""", file=f)
    for d in range(1, 10):
        for t in range(10):
            hs = " ".join(names[d,t,h] for h in range(10))
            print(f"private theorem pair{d}{t} : ∀ h, h < 10 → shard {d} {t} h = true :=\n  ten (fun h => shard {d} {t} h = true) {hs}\n",file=f)
        ts = " ".join(f"pair{d}{t}" for t in range(10))
        print(f"private theorem unit{d} : ∀ t, t < 10 → ∀ h, h < 10 → shard {d} t h = true :=\n  ten (fun t => ∀ h, h < 10 → shard {d} t h = true) {ts}\n",file=f)
    print("""theorem checked : ∀ u, 0 < u → u < 10 → ∀ t, t < 10 → ∀ h, h < 10 → shard u t h = true := by
  intro u hu hu'
  exact (ten (fun i => 0 < i → ∀ t, t < 10 → ∀ h, h < 10 → shard i t h = true)
    (fun h => by omega) (fun _ => unit1) (fun _ => unit2) (fun _ => unit3)
    (fun _ => unit4) (fun _ => unit5) (fun _ => unit6) (fun _ => unit7)
    (fun _ => unit8) (fun _ => unit9) u hu' hu)

end A381700.Sharp
""",file=f)
