"""Replay R84 certificates. --originals includes R81–83 and five source papers."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--originals", action="store_true")
    parser.add_argument("--python-only", action="store_true")
    args = parser.parse_args()
    python = [sys.executable, "-B"]
    if args.originals:
        command = python + [str(ROOT.parent/"direction"/"run.py"), "--originals"]
        if args.python_only:
            command.append("--python-only")
        subprocess.run(command, check=True)
    checks = ["joint", "five84", "audit32", "area84", "edge84", "one_short", "two_short"]
    if not args.python_only:
        checks.append("verify_sphere84")
    for name in checks:
        log = name.removeprefix("verify_") + ".log"
        result = subprocess.check_output(python + [name+".py"], cwd=ROOT,
                                         text=True, encoding="utf-8")
        expected = (ROOT/log).read_text(encoding="utf-8")
        if name == "verify_sphere84":
            # Toolchain platform may vary. The checker audits all axiom reports.
            result = result.splitlines()[1]
            expected = expected.splitlines()[1]
        if result != expected:
            raise ValueError(name+" certificate changed")
        print("PASS", name, flush=True)
    print("PASS requested checks for round 84")


if __name__ == "__main__":
    main()
