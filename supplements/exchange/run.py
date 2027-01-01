"""Replay R87. Use --originals to include R81 through R86 and source checks."""
from pathlib import Path
import argparse
import subprocess
import sys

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
        run('../unified/run.py','--originals', *(['--python-only'] if args.python_only else []))
    for script in ("Independent87.py","GraphAudit.py","Transfers.py","audit87.py","Network87.py",
                   "Layers.py","Total.py","Multibit.py","Relabel.py"):
        run(script)
    if args.python_only:
        print("SKIP Lean (Python only)")
    else:
        lines = subprocess.check_output([sys.executable,'-B','verify87.py'],cwd=ROOT,
                                        encoding='utf-8').splitlines()
        expected = (ROOT/'lean.log').read_text(encoding='utf-8').splitlines()
        # Platform in --version may differ. The audit checks the release and commit.
        clean = lambda ls: [s for s in ls if not s.startswith("Lean (version ")]
        if clean(lines) != clean(expected):
            raise ValueError("Lean inventory or source changed")
        for line in lines:
            if line.startswith("PASS "):
                print(line)
    print("PASS requested R87 checks")


if __name__=='__main__':
    main()
