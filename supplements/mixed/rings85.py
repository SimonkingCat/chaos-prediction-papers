"""R85. Integer color transitions and face counts, after degrees85.py."""
from functools import lru_cache
from pathlib import Path
import json
from faces85 import F, TOP, table, check_radii

if not __debug__:
    raise RuntimeError("Run without -O")

def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())

def inputs():
    data=read("ringfees85.json")
    cuts=[]
    for lam,fees in data["cuts"]:
        assert len(lam)==9 and all(type(x) is int and 0<=x<=130000 for x in lam)
        assert len(fees)==27 and all(type(x) is int for x in fees)
        hi=table([(int(i>=4),v) for i,v in enumerate(lam)])
        assert len(hi)==165
        for f,v in hi.items():
            b=sum(i>=4 for i in f)
            total=sum(fees[3*i+b-int(i>=4)] for i in f)
            assert v<=10000*(total+20)
        cuts.append((tuple(lam),tuple(fees)))
    return cuts,data["indices"]

def choices(cut,m,u,d):
    lam,fees=cut
    labels=range(4,9) if u else range(4)
    for k in range(max(0,d-(32-2*m)+(1-u)),min(d,m-u)+1):
        for z in range(int(0<k<d),min(k,d-k)+1):
            best=None
            for i in labels:
                a,b,c=fees[3*i:3*i+3]
                charge=(d-k-z)*a+2*z*b+(k-z)*c
                val=-(-2*TOP*lam[i]//10**6)+10000*charge
                best=val if best is None else min(best,val)
            yield k,z,best

def screen(m,profiles,cuts,indices):
    goal=4*(TOP-1)-(60-2*m)*200000
    @lru_cache(None)
    def cost(i,u,d):
        return max(v for k,z,v in choices(cuts[i],m,u,d))

    out={}
    for s,b in profiles:
        if all(sum(cost(i,u,d) for u,seq in enumerate((s,b)) for d in seq)>=goal
               for i in range(len(cuts))):
            out[tuple(s),tuple(b)]=None
    first=len(out)
    assert indices
    # Total degree <= 162. Pack (sum k, sum z) in base 256.
    for i in indices:
        @lru_cache(None)
        def calc(u,seq):
            if not seq:
                return {0:0}
            prev=calc(u,seq[:-1])
            nxt={}
            for k,z,c in choices(cuts[i],m,u,seq[-1]):
                step=k*256+z
                for t,r in prev.items():
                    key=t+step
                    if key not in nxt or c+r>nxt[key]:
                        nxt[key]=c+r
            return nxt
        for (s,b),pairs in list(out.items()):
            S=calc(0,s)
            B=calc(1,b)
            D=sum(b)
            if pairs is None:
                pairs=[]
                for t in B:
                    K,Z=divmod(t,256)
                    M=D-K
                    if K%2 or K>6*m-12 or (K-Z)%3 or K<Z:
                        continue
                    if not (Z<=M<=60-2*m) or 3*(60-2*m-M)<K-Z:
                        continue
                    if M*256+M-Z in S:
                        pairs.append((M,Z))
            pairs=[(M,Z) for M,Z in pairs
                   if S[M*256+M-Z]+B[(D-M)*256+Z]>=goal]
            if pairs:
                out[s,b]=pairs
            else:
                del out[s,b]
        calc.cache_clear()
    return first,[(s,b,sorted(p)) for (s,b),p in out.items()]

def run():
    assert F==10**12
    check_radii()
    cuts,idx=inputs()
    print("certificates",len(cuts),flush=True)
    data={}
    for j,prof in read("profiles85.json").items():
        first,rows=screen(int(j),prof,cuts,idx[j])
        data[j]=rows
        print(j,len(prof),first,len(rows),sum(len(p) for s,b,p in rows),flush=True)
    return data

if __name__=="__main__":
    assert json.loads(json.dumps(run())) == read("rings85.json")
