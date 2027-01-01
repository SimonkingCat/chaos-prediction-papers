"""Interactive single-case queries for the proven two-bit policies (R88)."""
if __package__:
    from . import DynamicSeven as network
else:
    import DynamicSeven as network
from functools import cache


@cache
def _table():
    return network.clockless()


@cache
def _timed(period,phase):
    # For a given time residue it suffices to see all matching times before
    # the tail, then two tail representatives. Never materialize all P phases.
    if period is None:
        times = [phase]
    else:
        times=[]
        t=phase
        while t<network.TAIL:
            times.append(t)
            t+=period
        times.extend([t,t+period])
    out={}
    for t in times:
        for u,x in zip(network.CLOSED,network.at(t)):
            key=(x&127,network.label(u,period))
            target=network.F[x]&127
            if out.setdefault(key,target)!=target:
                raise ValueError("phase and label collide")
    return out


def replay(period=None, closed=None, at=0):
    info=network.report(period)
    if type(at) is not int or at<0:
        raise ValueError("at must be a nonnegative integer")
    if closed is None:
        if at:
            raise ValueError("select an initial state for a time-specific forecast")
        return info
    if (not isinstance(closed,(tuple,list)) or len(closed)>2 or
        any(type(i) is not int or not 1<=i<=7 for i in closed)
        or len(set(closed))!=len(closed)):
        raise ValueError("初始关闭位置须为至多两个不同的 1 到 7 的整数")
    u=sum(1<<(i-1) for i in closed)
    row=network.CLOSED.index(u)
    obs=network.at(at)[row]&127
    phase=at if period is None else at%period
    if period is not None and period<8:
        mode="clockless"
        initial=m=int(network.INITIAL[row])
        visible=127-u
        # At time 13 the state (including the message and write count)
        # repeats every two epochs, verified independently in DynamicSeven.
        stop=at if at<13 else 13+(at-13)%2
        for _ in range(stop):
            visible,m=_table()[visible,m]
        assert visible==obs
        prediction,new=_table()[obs,m]
    else:
        mode="frozen"
        initial=m=new=network.label(u,period)
        prediction=_timed(period,phase)[obs,m]
    assert prediction==network.at(at+1)[row]&127
    def sites(x):
        return [i+1 for i in range(7) if x>>i&1]
    info.update(mode=mode,closed=sorted(closed),at=at,phase=phase,initial_label=initial,
                open_now=sites(obs),label=m,next_open=sites(prediction),
                next_label=new,rewrite=new!=m)
    return info


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    cases=0
    for p in (None,*range(1,17),101,10**25):
        for u in network.CLOSED:
            closed=[j+1 for j in range(7) if u>>j&1]
            writes=0
            for t in (*range(18),10**30+1):
                r=replay(p,closed,t)
                writes+=int(r["rewrite"])
                cases+=1
            assert writes<=r["rewrites_two_bits"]
    print("PASS",cases,"visible-state forecasts including very large clocks and epochs")


if __name__=="__main__":
    main()
