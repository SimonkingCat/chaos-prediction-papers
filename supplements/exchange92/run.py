"""R92 replay. Full mode requires g++ with OpenMP and Lean 4.33.1."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent


def run(*cmd, capture=False, **kw):
    p=subprocess.run(cmd,cwd=ROOT,encoding="utf-8",
                     stdout=subprocess.PIPE if capture else None,**kw)
    if p.returncode and capture:
        print(p.stdout,file=sys.stderr)
    p.check_returncode()
    return p.stdout


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only",action="store_true")
    parser.add_argument("--originals",action="store_true")
    args=parser.parse_args()
    py=[sys.executable,"-B","-u"]
    if args.originals:
        run(*py,"../pricing/run.py","--originals",*(["--python-only"] if args.python_only else []))
    for path in ["General.py","Hard92.py"]:
        run(*py,path)
    if args.python_only:
        run(*py,"Cells.py")
        print("SKIP C++ and Lean, relying on the supplied catalog")
    else:
        with TemporaryDirectory(prefix="twelve92-") as tmp:
            paths=[]
            for key,opt in [("core",[]),("cross",["-DR92_CROSS"])]:
                exe=Path(tmp)/key
                out=str(exe)+".dat"
                run(os.environ.get("CXX","g++"),"-std=c++17","-O3","-march=native",
                    "-fopenmp",*opt,"Twelve92.cpp","-o",str(exe))
                env=dict(os.environ,R92_EXPORT=out)
                env.setdefault("OMP_NUM_THREADS","4")
                log=run(str(exe),env=env,capture=True)
                if log!=(ROOT/(key+".log")).read_text():
                    raise ValueError("Unexpected search results for "+key)
                print(key,*log.splitlines()[-3:],sep="\n",flush=True)
                paths.append(out)
            run(*py,"Cells.py",*paths)
        log=run(*py,"verify92.py",capture=True)
        def clean(text):
            return [s for s in text.splitlines() if not s.startswith("Lean (version ")]
        if clean(log)!=clean((ROOT/"lean.log").read_text()):
            raise ValueError("Changed Lean sources or reports")
        for s in log.splitlines():
            if s.startswith("PASS "):
                print(s)
    print("PASS requested R92 checks")


if __name__=="__main__":
    main()
