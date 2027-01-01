"""Replay R91. Use --originals to include R81 through R90 and source checks."""
from pathlib import Path
import argparse
import subprocess
import sys
import os
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--originals',action='store_true')
    cli.add_argument('--python-only',action='store_true')
    args = cli.parse_args()
    def run(script,*opts):
        subprocess.run([sys.executable, '-B', script, *opts], cwd=ROOT, check=True)
    if args.originals:
        run('../lifetime/run.py','--originals', *(['--python-only'] if args.python_only else []))
    for script in ("Price.py","Hard.py","Clock.py","Period.py","Rows.py","Nine.py","Tree.py","Search.py"):
        run(script)
    if args.python_only:
        print("SKIP C++ and Lean (Python only)")
    else:
        with TemporaryDirectory(prefix="nine91-") as tmp:
            exe=Path(tmp)/"nine91"
            subprocess.run([os.environ.get("CXX","g++"),"-std=c++17","-O3",
                            "Nine91.cpp","-o",str(exe)],cwd=ROOT,check=True)
            subprocess.run([str(exe)],cwd=ROOT,check=True)
        result = subprocess.run([sys.executable,'-B','verify91.py'],cwd=ROOT,
                                encoding='utf-8',stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            result.check_returncode()
        lines = result.stdout.splitlines()
        expected = (ROOT/'lean.log').read_text(encoding='utf-8').splitlines()
        # Platform in --version may differ. The audit checks the release and commit.
        clean = lambda ls: [s for s in ls if not s.startswith("Lean (version ")]
        if clean(lines) != clean(expected):
            raise ValueError("Lean inventory or source changed")
        for line in lines:
            if line.startswith("PASS "):
                print(line)
    print("PASS requested R91 checks")


if __name__=='__main__':
    main()
