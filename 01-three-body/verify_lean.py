"""Cold compile three-body proofs and audit their reports."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = os.environ.get('LEAN','lean')
ALLOW = {'propext','Classical.choice','Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|ofReduceBool|ofReduceNat)\b')
PATTERN = r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"


def check():
    sources={p.stem:p for p in HERE.glob('*.lean')}
    done,active,seen=set(),set(),set()
    frozen=set('Core Tidal'.split())
    if not frozen<=sources.keys():
        raise RuntimeError(str(frozen-sources.keys()))
    print(subprocess.check_output([LEAN,'--version'],text=True).strip(),flush=True)
    with tempfile.TemporaryDirectory(prefix="verify3-") as root:
        env=dict(os.environ,LEAN_PATH=root)
        def build(name):
            if name in done or name=='Std':
                return
            if name in active:
                raise RuntimeError("cyclic import "+name)
            active.add(name)
            body=sources[name].read_bytes()
            text=body.decode('utf8')
            bad=FORBIDDEN.search(text)
            if bad:
                raise RuntimeError(name+" forbidden "+bad.group())
            for dep in re.findall(r'^import (\w+)$',text,re.M):
                build(dep)
            target=Path(root,name+'.lean')
            target.write_text(text,encoding="utf8")
            print('\n'+hashlib.sha256(body).hexdigest()+'  '+target.name,flush=True)
            proc=subprocess.run([LEAN,'-j1','-DwarningAsError=true','-o',name+'.olean',target.name],
                                cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(proc.stdout,end='',flush=True)
            proc.check_returncode()
            expected=re.findall(r'^#print axioms ([^\s]+)',text,re.M)
            public=re.findall(r'^theorem (\S+)',text,re.M)
            reports=re.findall(PATTERN,proc.stdout)
            if not public or len(expected)!=len(reports):
                raise ValueError('missing reports for '+name)
            names={k for k,_ in reports}
            missing=[v for v in public + expected if not any(k==v or k.endswith('.'+v) for k in names)]
            if missing:
                raise ValueError(str(missing))
            for item,axioms in reports:
                extra={a.strip() for a in axioms.split(',') if a.strip()}-ALLOW
                if extra or item in seen:
                    raise ValueError((item,extra))
                seen.add(item)
            active.remove(name)
            done.add(name)
        for key in sorted(sources):
            build(key)
    print('PASS three-body new reports', sum(len(re.findall(r'^#print axioms ',sources[k].read_text(),re.M)) for k in frozen))
    print('PASS three-body',len(done),'Lean modules,',len(seen),'distinct axiom reports.')


if __name__=='__main__':
    check()
