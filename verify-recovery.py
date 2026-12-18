"""Exact finite checks for §3.3 and Appendix A.3 of When Protection Requires Withdrawal.
Python 3.12, standard library. Run with assertions enabled, within resource limits.
"""
from functools import cache
from itertools import product
import resource
import time

if not __debug__:
    raise RuntimeError("Assertions are required")
N = 15
E = range(N)
F = (4, 9, 14)
D = range(5)
zero = (0,) * N
start = time.monotonic()


def report(*msg):
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(*msg, 'seconds=%.2f' % (time.monotonic()-start), 'peak_RSS_KiB=', rss, flush=True)


def rest(i, e):
    return (i-e) % N in range(1, N, 2)


def step(x, e):
    return tuple(max(0, v + (-3 if rest(i,e) else 2)) for i,v in enumerate(x))


def upper():
    candidates = [tuple(e for e in F if rest(i,e)) for i in E]
    assert all(1 <= len(c) <= 2 for c in candidates)
    assert [candidates[i] for i in (9,1,4)] == [(4,), (9,), (14,)]
    h = (3,5)*6 + (2,4,1)
    assert all(a<=b for a,b in zip(step(h,0),h[1:]+h[:1]))
    for e in E:
        y = h
        bound = tuple(h[(10-i)%N] for i in E) if e < 4 else h
        if e in (0,2):
            seq = range(e,e+5)
        elif e in (1,3):
            seq = (e,0,e+1,e+2,e+3)
        else:
            seq = (e,4 if e%2 else 0,3,2,1)
        for j in seq:
            y = step(y,j)
            assert max(y) <= 7
        assert all(a<=b for a,b in zip(y,bound))
    report("Upper bound: quiet step and 15 request responses passed")


# A height-d node has five ordered children of height d-1.
# Node 0 is empty at every height. Node 1 accepts the empty tuple.
nodes = [None, None]
index = {}
def node(children):
    if not any(children):
        return 0
    if children not in index:
        index[children] = len(nodes)
        nodes.append(children)
    return index[children]


@cache
def size(u):
    return u if u <= 1 else sum(map(size, nodes[u]))


@cache
def union(u,v):
    if not u or u == v: return v
    if not v: return u
    return node(tuple(map(union,nodes[u],nodes[v])))


@cache
def intersect(u,v):
    if not u or not v: return 0
    if u == v: return u
    return node(tuple(map(intersect,nodes[u],nodes[v])))


def contains(u,x):
    for a in x:
        if not u: return False
        u = nodes[u][a]
    return u == 1


@cache
def transition(increments):
    # None means an intermediate overload or a final coordinate outside D.
    def image(x):
        for delta in increments:
            x = max(0,x+delta)
            if x > 6: return None
        return x if x <= 4 else None
    return tuple(map(image,D))


def maps(seq):
    return tuple(transition(tuple(-3 if rest(i,e) else 2 for e in seq)) for i in E)


def preimage(u, tables):
    # A memo is local to one sequence. Node height determines coordinate i.
    memo = {0:0,1:1}
    def visit(v,i):
        if v not in memo:
            row = nodes[v]
            memo[v] = node(tuple(0 if k is None else visit(row[k],i+1) for k in tables[i]))
        return memo[v]
    return visit(u,0)


def choices(u, family):
    out = 0
    for tables in family:
        out = union(out,preimage(u,tables))
    return out


def successors_from_zero(f, quiet):
    for tail in product(E, repeat=4):
        x = step(zero,f)
        for e in tail:
            x = step(x,e)
            if max(x)>6: break
        else:
            if max(x)<=4 and contains(quiet,x):
                yield maps((f,)+tail)


def lower():
    all_states = 1
    for _ in E:
        all_states = node((all_states,)*5)
    quiet_steps = [maps((e,)) for e in E]
    assert size(all_states) == 5**15
    assert size(preimage(all_states,quiet_steps[0])) == 3**8 * 5**7
    report("Single step passed")
    assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 131072
    u = all_states
    for j in range(1,101):
        v = choices(u,quiet_steps)
        report("Q",j,size(v),"nodes",len(nodes))
        if u == v: break
        u = v
    else: raise AssertionError("quiet iteration limit")
    assert size(u) == 1918868854
    family = [list(successors_from_zero(f,u)) for f in F]
    report("Retained continuations",list(map(len,family)))
    assert all(len(fs)==252 for fs in family)
    counts = []
    for j in range(1,13):
        v = choices(u,quiet_steps)
        for fs in family:
            v = intersect(v,choices(u,fs))
        u = v
        counts.append(size(u))
        report("Phi",j,size(u),"nodes",len(nodes))
        union.cache_clear()
        intersect.cache_clear()
    assert counts[-3:] == [30181884,128948,0] and u == 0
    report("Lower bound: empty set confirmed")


if __name__ == "__main__":
    upper()
    lower()
