"""Exact lifetime rewrite caps in unifilar prediction systems. Standard library.
Regenerating optional discovery witnesses only: Python-SAT (see discover).
"""
from itertools import combinations
from pathlib import Path
from collections import defaultdict
import json
if __package__:
    from ..renewal import Shock as S
else:
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
    from supplements.renewal import Shock as S

ROOT=Path(__file__).resolve().parent
MENU={"single": [0]+[1<<i for i in range(7)],
      "joint":[j for j in range(128) if not S.critical(j)]}


def network(menu):
    graph=S._graph(tuple(menu))
    return {x:{o:(y%128,y) for o,y in row} for x,row in graph.items()}


def structure(rows):
    """All states must be reachable. Same observation + answer determines next state."""
    after={}
    index=defaultdict(list)
    for x,row in rows.items():
        if not row:
            raise ValueError("no observations")
        for o,(v,y) in row.items():
            if y not in rows or after.setdefault((o,v),y)!=y:
                raise ValueError("requires a determined successor")
            index[o].append((x,v))
    C={x:set() for x in rows}
    for group in index.values():
        for (x,v),(y,w) in combinations(group,2):
            if v!=w:
                C[x].add(y)
                C[y].add(x)
    N={x:{y for v,y in row.values()} for x,row in rows.items()}
    return N,C


def unlimited(rows):
    """Least worst total with freely chosen finite alphabet. None iff unbounded."""
    N,C=structure(rows)
    R={x:ys|{x} for x,ys in N.items()}
    for v in rows:
        for x in rows:
            if v in R[x]:
                R[x].update(R[v])
    # Propagate the minimum remaining budget. Every incompatible fork costs one.
    level=dict.fromkeys(rows,0)
    for _ in range(len(rows)**2+1):
        new={}
        for x,r in R.items():
            h=max(level[y] for y in r)
            fork=any(level[y]==h and any(level[z]==h for z in C[y]&r) for y in r)
            new[x]=h+int(fork)
        if new==level:
            labels={x:[j for j,y in enumerate(rows) if x in R[y] and level[x]==level[y]]
                    for x in rows}
            return {x:(labels[x],level[x]) for x in rows}
        if max(new.values())>=len(rows):
            return None
        level=new
    raise AssertionError("nonmonotone levels")


def compile_table(rows,witness,k,H):
    """Check the inequalities, compile and replay every listed state and label."""
    N,C=structure(rows)
    if set(witness)!=set(rows):
        raise ValueError("incomplete certificate")
    T={}
    for x,(labels,h) in witness.items():
        assert labels and all(type(l) is int and 0<=l<k for l in labels)
        assert type(h) is int and 0<=h<=H
        assert all(not set(labels).intersection(witness[y][0]) for y in C[x])
        for m in labels:
            for o,(v,y) in rows[x].items():
                dst,r=witness[y]
                nxt=m if m in dst else dst[0]
                assert r+int(m!=nxt)<=h
                assert T.setdefault((m,o),(v,nxt))==(v,nxt)
    return T


def clauses(rows,k,H,pins=()):
    """q(x,t) denotes remaining level at least t. Return a DIMACS-style CNF."""
    N,C=structure(rows)
    idx={x:j for j,x in enumerate(sorted(rows))}
    def a(x,i):
        return idx[x]*(k+H+2)+i+1
    def q(x,t):
        return a(x,k+t)
    cnf=[]
    for x in sorted(rows):
        cnf.append([a(x,i) for i in range(k)])
        for y in sorted(C[x]):
            if x<y:
                for i in range(k):
                    cnf.append([-a(x,i),-a(y,i)])
        cnf.extend([[q(x,0)],[-q(x,H+1)]])
        for t in range(H+1):
            cnf.append([-q(x,t+1),q(x,t)])
        for y in sorted(N[x]-{x}):
            for t in range(H+1):
                cnf.append([-q(y,t),q(x,t)])
                for i in range(k):
                    cnf.append([-q(y,t),-a(x,i),a(y,i),q(x,t+1)])
    assert len(pins)<=k and all(y in C[x] for x,y in combinations(pins,2))
    for i,x in enumerate(pins):
        cnf.append([a(x,i)])
    def decode(model):
        pos=set(model)
        return {x:([i for i in range(k) if a(x,i) in pos],
                   max(t for t in range(H+1) if q(x,t) in pos)) for x in rows}
    return cnf,decode


PINS=(127,255,383,511)
CAPS={"single":{5:8,6:7,7:6},"joint":{5:9}}


def discover():
    """Optional discovery only. Replaying the shipped proof never calls a solver."""
    from pysat.solvers import Solver
    data={}
    for kind,items in CAPS.items():
        rows=network(MENU[kind])
        data[kind]={}
        for k,h in items.items():
            cnf,decode=clauses(rows,k,h,PINS)
            with Solver(name="cadical195",bootstrap_with=cnf) as s:
                assert s.solve()
                w=decode(s.get_model())
                compile_table(rows,w,k,h)
                data[kind][k]=w
            if kind=="single" and k<7:
                cnf,_=clauses(rows,k,h-1,PINS)
                with Solver(name="glucose42",with_proof=True,bootstrap_with=cnf) as s:
                    assert not s.solve()
                    proof=[r for r in s.get_proof() if not r.startswith("d ")]
                (ROOT/f"cap{k}.rup").write_text("\n".join(proof)+"\n")
    (ROOT/"witness.json").write_text(json.dumps(data,separators=(",",":"))+"\n")


def verify_rup(cnf,lines):
    """Check each learned clause by assuming its negation and propagating to conflict."""
    units=[]
    uses=defaultdict(list)
    db=[]
    def add(clause):
        c=tuple(dict.fromkeys(clause))
        if len(c)==1:
            units.append(c[0])
        for x in c:
            uses[x].append(len(db))
        db.append(c)
    for c in cnf:
        add(c)
    def conflict(test):
        queue=units+[-l for l in test]
        known=set()
        remaining=list(map(len,db))
        for lit in queue:
            if lit in known:
                continue
            if -lit in known:
                return True
            known.add(lit)
            for j in uses[-lit]:
                remaining[j]-=1
                if remaining[j]==0:
                    return True
                if remaining[j]==1:
                    queue.append(next(v for v in db[j] if -v not in known))
        return False
    for i,line in enumerate(lines):
        clause=list(map(int,line.split()))
        assert clause and clause.pop()==0 and 0 not in clause
        assert conflict(clause),i
        if not clause:
            assert i+1==len(lines)
            return len(lines)
        add(clause)
    raise ValueError("proof lacks a final contradiction")

def report(menu="single",labels=5):
    """Optimal uniform cap and one attaining path for the supplied controller."""
    if type(labels) is not int or labels<4 or menu not in MENU:
        raise ValueError("use single or joint and at least four labels")
    masks=MENU[menu]
    rows=network(masks)
    result=dict(menu=menu,labels=labels,states=len(rows),observations=sum(map(len,rows.values())),
                rate=int(labels==4),cap=None,worst=None)
    if labels==4:
        return result
    k=min(labels,max(CAPS[menu]))
    H=CAPS[menu][k]
    data=json.loads((ROOT/"witness.json").read_text())[menu][str(k)]
    w={int(x):pair for x,pair in data.items()}
    table=compile_table(rows,w,k,H)
    # Maximize cost over paths of length <= t, retaining a shortest maximizer.
    best={(x,l):(0,()) for x,(ls,h) in w.items() for l in ls}
    for _ in range(len(best)):
        new=best.copy()
        for (x,m),(z,path) in best.items():
            for o,(v,y) in rows[x].items():
                ans,n=table[m,o]
                assert ans==v
                cost,tail=best[y,n]
                if cost+int(n!=m)>new[x,m][0]:
                    new[x,m]=(cost+int(n!=m),(o,)+tail)
        if new==best:
            break
        best=new
    else:
        raise AssertionError("positive cycle")
    cost,path,x=max((*best[x,w[x][0][0]],x) for x in S.INIT)
    assert cost==H
    closed=511-(x&511)
    m=w[x][0][0]
    trace=[]
    for i,o in enumerate(path):
        d=next(j for j in (masks if i else [0]) if (x&127)&~j==o)
        y=S.F[x&511&~d]
        ans,n=table[m,o]
        assert ans==y%128 and n in w[y][0]
        trace.append(dict(epoch=i,shock=d,visible=o,label=m,prediction=ans,
                          next_label=n,rewrite=m!=n))
        x,m=y,n
    assert sum(t["rewrite"] for t in trace)==H
    result.update(cap=H,keys=len(table),worst=dict(initial_closure=closed,trace=trace))
    return result


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert len(S.INIT)==29 and set(MENU["single"])<=set(MENU["joint"])
    assert S.report(MENU["single"],4)["rate"]==1
    for kind,items in CAPS.items():
        rows=network(MENU[kind])
        u=unlimited(rows)
        H=max(h for _,h in u.values())
        assert H==min(items.values())
        compile_table(rows,u,len(rows),H)
        print("PASS",kind,len(MENU[kind]),"masks",len(rows),"states",
              sum(map(len,rows.values())),"edges, unlimited minimum",H)
        for k,h in items.items():
            info=report(kind,k)
            print("PASS",kind,k,"labels, cap",info["cap"],"attained by step",
                  len(info["worst"]["trace"]))
            if h>H:
                cnf,_=clauses(rows,k,h-1,PINS)
                proof=(ROOT/f"cap{k}.rup").read_text().splitlines()
                print("PASS infeasible cap",h-1,"CNF",len(cnf),"RUP",
                      verify_rup(cnf,proof))
    assert unlimited({0:{0:(1,1)},1:{0:(0,0)}}) is None


if __name__=="__main__":
    main()
