"""Rebuild joint resource certificates, graph and block checks, and Lean audits."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--originals', action='store_true')
    cli.add_argument('--python-only', action='store_true')
    args = cli.parse_args()
    def run(script,*opts):
        subprocess.run([sys.executable, '-B', script, *opts], cwd=ROOT, check=True)
    if args.originals:
        run('../mixed/run.py','--originals', *(['--python-only'] if args.python_only else []))
    for script in ('finite86.py','blocks86.py','triple86.py','cycles86.py','check86.py'):
        run(script)
    if args.python_only:
        print("SKIP Lean (Python only)")
    else:
        for script,log in [('verify_lean86.py','lean.log'),('verify_blocks86.py','blocks_lean.log')]:
            lines = subprocess.check_output([sys.executable,'-B',script],cwd=ROOT,
                                            encoding='utf-8').splitlines()
            expected = (ROOT/log).read_text(encoding='utf-8').splitlines()
            if lines[1:] != expected[1:]:
                raise ValueError("Lean inventory or source changed: "+script)
            print(lines[-1])
    print("PASS requested R86 checks")


if __name__ == '__main__':
    main()
