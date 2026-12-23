"""Regenerate the illustrated guide and the English note with Typst 0.15.2."""
from hashlib import sha256
from pathlib import Path
import typst

here = Path(__file__).resolve().parent
root = here.parent
manifest = root / "PROOF.sha256"
digest = sha256(manifest.read_bytes()).hexdigest()
if (here / "proof-id.txt").read_text().strip() != digest:
    raise SystemExit("The digest printed in the paper does not match PROOF.sha256.")
for line in manifest.read_text().splitlines():
    expected, name = line.split("  ", 1)
    # The archived guide is also covered. Rebuilding can change the PDF bytes
    # on a machine with other fonts. Only the source files are build inputs.
    if not name.endswith(".pdf") and sha256((root / name).read_bytes()).hexdigest() != expected:
        raise SystemExit("Changed input: " + name)

for name in ("guide-zh", "A381700-Sharp"):
    src = here / (name + ".typ")
    try:
        data, warnings = typst.compile_with_warnings(str(src))
    except typst.TypstError as error:
        raise SystemExit(error.diagnostic)
    if warnings:
        raise SystemExit(str(warnings))
    src.with_suffix(".pdf").write_bytes(data)
    print(sha256(data).hexdigest(), name + ".pdf")
