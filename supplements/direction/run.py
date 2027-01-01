"""Reproduce R83. Add --originals to run R82, R81 and all their source checks."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python-only',action='store_true')
    parser.add_argument('--originals',action='store_true')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError("Run without -O")
    cmd=[sys.executable,'-B']
    if args.originals:
        subprocess.run(cmd+[str(ROOT.parent/'uncertainty'/'run.py'),'--originals']
                       +(['--python-only'] if args.python_only else []),check=True)
    checks={i:i for i in ['checks','bits','upper32','latency','correlation','noise','solver']}
    if not args.python_only:checks['verify83']='formal'
    for file,record in checks.items():
        run=subprocess.run(cmd+[file+'.py'],cwd=ROOT,stdout=subprocess.PIPE,
                           text=True,encoding='utf8',check=True)
        expected=(ROOT/(record+'.log')).read_text(encoding='utf8')
        if file=='verify83':
            matches=run.stdout.splitlines()[1]==expected.splitlines()[1]
        else:matches=run.stdout==expected
        if not matches:raise ValueError(file+' audit changed')
        print('PASS',file,flush=True)
    print("PASS requested checks for round 83")

if __name__=='__main__':main()
