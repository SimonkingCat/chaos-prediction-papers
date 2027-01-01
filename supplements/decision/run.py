"""Replay the complete companion in place. Use --python-only to skip Lean."""
import subprocess, argparse, sys
from pathlib import Path
import ast,re
BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[1]

def replay(path, logfile, *args):
    print('checking',path.parent.name,path.name,flush=True)
    run=subprocess.run([sys.executable,'-B',path.name,*args],cwd=path.parent,
                       stdout=subprocess.PIPE,check=True,text=True,encoding='utf8')
    expected=(path.parent/logfile).read_text(encoding='utf8')
    if logfile=='lean.log':
        # verify_lean.py checks toolchain and axioms. Compare source hashes here.
        if run.stdout.splitlines()[1]!=expected.splitlines()[1]:
            raise ValueError("Lean source hash changed")
        # Do not assume the same OS, CPU target or order of Lean's axiom sets.
        return run.stdout
    if run.stdout!=expected:
        raise ValueError('Output changed in '+str(path))
    return run.stdout

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python-only',action='store_true')
    parser.add_argument('--originals',action='store_true',help='also rerun all five source-paper checkers')
    a=parser.parse_args()
    if not __debug__:raise RuntimeError('Enable assertions')
    if a.originals:
        for name in ['15-intervention','16-active','43-signals','44-lag','45-guard']:
            text=replay(ROOT/name/'check.py','verification.log')
            if name=='43-signals':
                import ordered,inspect
                rows=re.findall(r'^shock [1-5] costs (\[.*?\])',text,re.M)
                body=ast.parse(inspect.getsource(ordered.check43))
                table=ast.literal_eval(body.body[0].body[0].value)
                if [tuple(ast.literal_eval(v)) for v in rows]!=list(table):
                    raise ValueError('paper 43 cost mismatch')
    for name,fn in [('ordered','ordered'),('cuts','snap'),('transfer','transfer'),
                    ('guard','guard'),('active_frontier','verification'),
                    ('prefix_benchmark','prefix')]:
        replay(BASE/(name+'.py'),fn+'.log')
    replay(BASE/'portfolio.py','portfolio.log','--check')
    if not a.python_only:replay(BASE/'verify_lean.py','lean.log')
    for name,fn in [('checks','verification'),('disk','disk'),('impulse','impulse')]:
        replay(BASE.parent/'analytic'/(name+'.py'),fn+'.log')
    print('PASS requested checks matched the archived logs.')
