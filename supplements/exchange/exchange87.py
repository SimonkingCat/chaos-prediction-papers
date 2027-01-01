"""Exact formulas for two different R87 cost models. Integer counts only."""
def natural(*numbers):
    if any(type(x) is not int or x < 0 for x in numbers):
        raise ValueError("use nonnegative integers")


def graph(ranks, n, bits, *, labels=None, reads=None):
    """Components of orders r+1, one essential read-once function per vertex.
    Full cube. Also valid on representative-rich promises with no label limit.
    """
    ranks = tuple(ranks)
    natural(n, bits, *ranks)
    if not ranks or min(ranks) == 0 or n < sum(ranks)+len(ranks):
        raise ValueError("need positive ranks and at least one input per vertex")
    if reads is None:
        reads = n
    natural(reads)
    if labels is not None:
        natural(labels)
        if not labels:
            raise ValueError("need at least one label")
    cap = bits if labels is None else min(bits, labels.bit_length()-1)
    rho = sum(ranks)
    if cap < rho or reads < n:
        return None
    order = sorted(range(len(ranks)), key=lambda i:(-ranks[i], i))
    def design(rate):
        opened = order[:rate-rho]
        split = max(0, min(rate,n)-rho-len(ranks))
        cost = n-len(ranks)-sum(ranks[i] for i in opened)-split
        return dict(gates=cost, vertex_outputs_for=opened, removed_tree_gates=split)
    row = design(cap)
    old = design(cap-1)["gates"] if cap > rho else None
    return dict(inputs=n, minimum_bits=rho, effective_cap=cap, used_bits=min(cap,n),
                gain_at_cap=None if old is None else old-row["gates"], **row)


def shared(k, counts, bits, prep):
    """Task j reports AND(x_1,...,x_k) XOR y_j. Stored bits are wires.
    Independent restarts, with only the stored data and raw wires surviving.
    Returns separate minima for online total, online peak and paid total.
    """
    w = tuple(counts)
    natural(k, bits, prep, *w)
    if k < 2 or not w or min(w) == 0:
        raise ValueError("need k>=2 and positive repetition counts")
    order = sorted(range(len(w)), key=lambda j:(-w[j],j))
    s, W = len(w), sum(w)
    designs = []

    def add(name, cost, length, answered, unit, peak):
        subtotal = unit * (W - prefix_count[answered])
        designs.append(dict(plan=name, setup=cost, prefix_length=length,
                            stored_targets=answered, per_remaining=unit,
                            online=subtotal, peak=peak, total=cost+subtotal))

    prefix_count = [0]
    for j in order:
        prefix_count.append(prefix_count[-1]+w[j])
    add("none", 0, 0, 0, k, k)
    if bits and prep:
        g = min(prep, k-1)
        add("prefix", g, g+1, 0, k-g, k-g)
        if prep >= k-1:
            for t in range(1, min(bits-1, prep-k+1, s-1)+1):
                add("core+targets", k-1+t, k, t, 1, 1)
            t = min(bits,s)
            if prep >= k-1+t:
                rem = 2 if t < s else 0
                add("targets", k-1+t, 0, t, rem, rem)
    online = min(designs, key=lambda d:(d["online"],d["total"],d["peak"]))
    paid = min(designs, key=lambda d:(d["total"],d["setup"]))
    return dict(core_size=k, requests=W, raw_total=k*W, raw_peak=k,
                priority=order, peak_optimum=min(d["peak"] for d in designs),
                min_online=online, min_paid=paid,
                net_saved=k*W-paid["total"], gross_saved=k*W-online["online"])
