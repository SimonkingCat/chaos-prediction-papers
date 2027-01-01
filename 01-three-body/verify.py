"""Run the manuscript's exact checks with no cached Lean compilation."""
from pathlib import Path
import subprocess
import sys
import hashlib
import sympy
here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use Python without optimizations")
print("Python", sys.version.split()[0], "SymPy", sympy.__version__, flush=True)
for file in sorted(here.glob('*.py')):
    print(hashlib.sha256(file.read_bytes()).hexdigest(), file.name, flush=True)
for name in ("rank_check", "core_check", "tidal_check", "verify_lean"):
    print("\n--", name, "--", flush=True)
    subprocess.run([sys.executable, "-B", name+".py"], cwd=here, check=True)
print("PASS all finite checks. Scope is documented in the paper.")
