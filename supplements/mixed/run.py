"""Replay R85 certificates. --originals includes R81–84 and five source papers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--originals", action="store_true")
    parser.add_argument("--python-only", action="store_true",
                        help="skip Lean and C++ enumerations")
    args = parser.parse_args()
    python = [sys.executable, "-B"]
    if args.originals:
        command = python + [str(ROOT.parent/"frontier"/"run.py"), "--originals"]
        if args.python_only:
            command.append("--python-only")
        subprocess.run(command, check=True)
    checks = ["two85", "local85", "twelve85", "eleven85", "bound85",
              "degrees85", "rings85", "ten85", "witnesses85", "shape85", "packing85"]
    if not args.python_only:
        checks.extend(["verify_prefix85", "three85"])
    else:
        checks.remove("two85")
        print("SKIP two85, three85 (C++17) and verify_prefix85 (Lean)")
    def verify(name):
        log = name.removeprefix("verify_") + ".log"
        result = subprocess.check_output(python + [name+".py"], cwd=ROOT,
                                         text=True, encoding="utf-8")
        expected = (ROOT/log).read_text(encoding="utf-8")
        if name == "verify_prefix85":
            # Toolchain platform may vary. The checker audits all axiom reports.
            result = result.splitlines()[1]
            expected = expected.splitlines()[1]
        if result != expected:
            raise ValueError(name+" certificate changed")
        return name

    concurrent = int(os.environ.get("MIXED_WORKERS", "1")) > 1 and not args.python_only
    with ThreadPoolExecutor(max_workers=3 if concurrent else 1) as pool:
        order = checks[-1:] + checks[:-1] if concurrent else checks
        results = {name: pool.submit(verify, name) for name in order}
        for name in checks:
            print("PASS", results[name].result(), flush=True)
    print("PASS requested checks for round 85")


if __name__ == "__main__":
    main()
