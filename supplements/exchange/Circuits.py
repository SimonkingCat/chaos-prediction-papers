"""Exact finite-wire exploration with fan-out. Python 3.10+. Small instances only.

A bit mask encodes a function on allowed row indices. Wire identifiers are
their truth masks, normalized up to free inversion. No full-cube assumption.
"""
from itertools import combinations


def subsets(items, cap):
    for k in range(min(len(items),cap)+1):
        yield from combinations(items,k)


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


class Circuit:
    def __init__(self, domain, raw):
        if type(domain) is not int or domain <= 0:
            raise ValueError("positive mask of legal rows required")
        self.X = domain
        self.raw = self.pool(raw)

    def norm(self, w):
        if type(w) is not int or w < 0:
            raise ValueError("nonnegative integer mask required")
        w &= self.X
        return min(w,self.X^w)

    def pool(self, items):
        return frozenset(self.norm(x) for x in items) - {0}

    def gates(self,a,b):
        # AND of literals and XOR (output negation free) exhaust two-input
        # functions depending on both inputs. op code 0..4 in this order.
        for z in (a&b, a&(self.X^b), (self.X^a)&b, (self.X^a)&(self.X^b), a^b):
            yield self.norm(z)

    def layers(self, initial, cap):
        # The pool is a sufficient state, not just the last produced bit.
        level = {self.pool(initial): ()}
        for g in range(cap+1):
            if not level:
                return
            yield level
            if g == cap:
                return
            nxt = {}
            for pool, program in level.items():
                for a,b in combinations(sorted(pool),2):
                    for op,v in enumerate(self.gates(a,b)):
                        if v and v not in pool:
                            nxt.setdefault(pool | {v}, program + ((a,b,op,v),))
            level = nxt

    def replay(self, start, program):
        pool = self.pool(start)
        for a,b,op,z in program:
            assert a in pool and b in pool and 0 <= op < 5
            assert list(self.gates(a,b))[op] == z
            pool = pool | {z}
        return pool

    def cells(self, outputs):
        groups = {0:self.X}
        for j,v in enumerate(outputs):
            refined = {}
            for key,S in groups.items():
                if S & v:
                    refined[key | (1<<j)] = S & v
                if S & ~v:
                    refined[key] = S & ~v
            groups = refined
        return groups

    def encoder(self, actions, bits, cap, *, reads=None, labels=None):
        """Find a smallest sender within caps. actions[row] masks acceptable
        plans. Returns a witness with decoder or None within the specified caps.
        """
        if reads is None:
            reads = len(self.raw)
        if labels is None:
            labels = 1 << bits if type(bits) is int and bits >= 0 else 0
        if any(type(v) is not int or v < 0 for v in (reads,bits,cap,labels)):
            raise ValueError("nonnegative integer caps required")
        if any(type(actions[i]) is not int or actions[i] < 0 for i in positions(self.X)):
            raise ValueError("nonnegative action masks required")
        best = None
        # Extra unused probes are free up to the cap: pad the initial set.
        for picked in combinations(sorted(self.raw), min(reads,len(self.raw))):
            limit = cap if best is None else len(best["program"])-1
            seen = set()
            for level in self.layers(picked,limit):
                for wires,instr in level.items():
                    for out in subsets(sorted(wires),bits):
                        if out in seen:
                            continue
                        seen.add(out)
                        groups = self.cells(out)
                        if len(groups)>labels:
                            continue
                        plans = {}
                        for key,S in groups.items():
                            common = -1
                            for i in positions(S):
                                common &= actions[i]
                            if not common:
                                break
                            plans[key] = (common & -common).bit_length()-1
                        else:
                            best = dict(inputs=picked, program=instr, send=out, actions=plans)
                            break
                    else:
                        continue
                    break
                else:
                    continue
                break
            if best is not None and not best["program"]:
                break
        return best

    def residual(self, hints, targets, cap):
        """Exact separate minimal gate programs for scalar targets up to cap.
        The caller may request an arbitrary finite set of future jobs.
        """
        needed = self.pool(targets)
        programs = {0:()}
        start = self.raw.union(self.pool(hints))
        for v in start.intersection(needed):
            programs[v] = ()
        if len(programs)>len(needed):
            return programs
        # Try each final instruction without materializing the final level.
        for level in self.layers(start,cap-1):
            for pool,prog in level.items():
                for a,b in combinations(sorted(pool),2):
                    for op,v in enumerate(self.gates(a,b)):
                        if v in needed and v not in programs:
                            programs[v] = prog + ((a,b,op,v),)
                            if len(programs)>len(needed):
                                return programs
        return programs

    def portfolios(self, targets, prep, bits, online):
        """Every useful stored wire set at its least setup cost, including
        the empty set. Yield (wires, setup program, individual programs).
        Only yield when all requested jobs are possible within online cap.
        """
        if any(type(x) is not int or x<0 for x in (prep,bits,online)):
            raise ValueError("nonnegative integer caps required")
        targets = tuple(self.norm(t) for t in targets)
        seen = set()
        for level in self.layers(self.raw,prep):
            for pool,pre in level.items():
                for h in subsets(sorted(pool-self.raw),bits):
                    if h in seen:
                        continue
                    seen.add(h)
                    programs = self.residual(h,targets,online)
                    if all(y in programs for y in targets):
                        yield h,pre,tuple(programs[y] for y in targets)


def constants3():
    return tuple(sum(1 << i for i in range(8) if i>>j & 1) for j in range(3))


def all_scalar(machine, max_gates=4, width=3):
    """Catalogue all scalar tasks by decoder cells on *the actual domain*.
    Stop a given width after all functions were reached.
    """
    tables = [{} for _ in range(width)]
    done = set()
    for g,level in enumerate(machine.layers(machine.raw,max_gates)):
        for pool in level:
            for b in range(1,width+1):
                if len(tables[b-1]) == 1<<machine.X.bit_count():
                    continue
                for outputs in combinations(sorted(pool),min(b,len(pool))):
                    if (b,outputs) in done:
                        continue
                    done.add((b,outputs))
                    possible = {0}
                    for cell in machine.cells(outputs).values():
                        possible |= {r|cell for r in possible}
                    for target in possible:
                        tables[b-1].setdefault(target,g)
            if all(len(t) == 1<<machine.X.bit_count() for t in tables):
                return tables
    return tables
