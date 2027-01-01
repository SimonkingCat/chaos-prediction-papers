"""Recheck R82 alone. Optionally include all R81 and original checks."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python-only',action='store_true')
    parser.add_argument('--originals',action='store_true',help="include R81 and its five originals")
    args=parser.parse_args()
    if not __debug__:raise RuntimeError("Run without -O")
    cmd=[sys.executable,'-B']
    if args.originals:
        subprocess.run(cmd+[str(ROOT.parent/'decision'/'run.py'),'--originals']
                       +(['--python-only'] if args.python_only else []),check=True)
    checks={i:i for i in ['verify','sensing','orientation','certified_series','segments']}
    if not args.python_only:checks['verify82']='formal'
    for file,record in checks.items():
        run=subprocess.run(cmd+[file+'.py'],cwd=ROOT,capture_output=False,stdout=subprocess.PIPE,
                           text=True,encoding='utf8',check=True)
        expected=(ROOT/(record+'.log')).read_text(encoding='utf8')
        if file=='verify82':
            # The checker audits all axiom sets. Platform labels may differ.
            matches=run.stdout.splitlines()[1]==expected.splitlines()[1]
        else:matches=run.stdout==expected
        if not matches:raise ValueError(file+' audit changed')
        print('PASS',file,flush=True)
    print("PASS requested checks for round 82")

if __name__=='__main__':main()
