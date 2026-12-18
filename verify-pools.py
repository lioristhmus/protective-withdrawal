"""Independent finite checks for the eligibility counts in §§3.1, A.2 and C.3."""
from itertools import combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions are required")

def check_indices(n):
    # Construct eligible holders from the break sets, independently of Appendix A.
    holders = range(n)
    Z = [{(e+j)%n for j in range(1,n,2)} for e in holders]
    E = [{e for e in holders if i in Z[e]} for i in holders]
    for i in holders:
        assert E[i-1].isdisjoint(E[i])
        assert E[i-1] | E[i] == set(holders)-{i}
        assert E[i] | E[(i+1)%n] == set(holders)-{(i+1)%n}
    return E

check_indices(3)
E = check_indices(15)
print("Partition verified for n = 3, 15")
U,V = {0,1,5,6,10,11},{2,3,7,8,12,13}
outside = {4,9,14}
windows = [{(t+j)%15 for j in range(5)} for t in range(15)]
def test(S):
    return min(len(S & B) for B in E)>=3, all(S & B & W for W in windows for B in E)
def gaps(S):
    p = sorted(S)
    return all((y-x)%2 for x,y in zip(p,p[1:]+[p[0]+15]))
def parity(S):
    for t in range(15):
        hits = [j%2 for j in range(5) if (t+j)%15 in S]
        if sum(x!=y for x,y in zip(hits,hits[1:])) < 2: return False
    return True
for banned,bounds,works in [(set(),(7,7),True),(U,(4,5),True),(V,(4,5),True),(U|V,(1,2),False)]:
    counts = [len(B-banned) for B in E]
    assert (min(counts),max(counts)) == bounds
    assert test(set(range(15))-banned)==(works,works)
assert E[1] & outside == {9}
finite,optimal = Counter(),Counter()
for m in range(13):
    for names in combinations(sorted(U|V),m):
        S = outside | set(names)
        f,o = test(S)
        if m == 4: assert f == gaps(S)
        if m == 6 and o: print("At capacity 29:",names)
        assert o == parity(S)
        if f: finite[m]+=1
        if o: optimal[m]+=1
assert min(finite)==4 and finite[4]==30 and test(outside|{0,1,2,3})[0]
assert min(optimal)==6 and optimal[6]==3
print("All 4096 pools checked, minimum additions (lists): finite 4 (30), capacity 29 6 (3).")
