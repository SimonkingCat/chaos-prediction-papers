"""Replay only R93 and its two R82 numerical dependencies."""
from pathlib import Path
import os
import subprocess
import sys
import argparse
from Inverse import ROOT as TICKS

HERE=Path(__file__).resolve().parent


def run(path):
    p=subprocess.run([sys.executable,"-B",path.name],cwd=path.parent,
                     env=dict(os.environ,PYTHONOPTIMIZE=""),text=True,
                     stdout=subprocess.PIPE)
    if p.returncode:
        print(p.stdout,file=sys.stderr)
        p.check_returncode()
    return p.stdout


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only",action="store_true",help="skip Lean")
    a=parser.parse_args()
    for name in ["certified_series","segments"]:
        src=HERE.parent/"uncertainty"/(name+".py")
        log=run(src)
        if log!=src.with_suffix(".log").read_text():
            raise ValueError("R82 output mismatch: "+name)
        if name=="segments":
            for j,k in TICKS.items():
                assert f"j = {j} ticks {k} {k+1} time" in log
        print("PASS R82",name,flush=True)
    for name in ["Return","Fold","Newton","Inverse"]:
        print(run(HERE/(name+".py")),end="",flush=True)
    if a.python_only:
        print("SKIP Lean")
    else:
        log=run(HERE/"verify93.py")
        def clean(txt):
            return [r for r in txt.splitlines() if not r.startswith("Lean (version ")]
        if clean(log)!=clean((HERE/"lean.log").read_text()):
            raise ValueError("Lean report mismatch")
        print(*[s for s in log.splitlines() if s.startswith("PASS ")],sep="\n")
    print("PASS requested R93 checks")


if __name__=="__main__":
    main()
