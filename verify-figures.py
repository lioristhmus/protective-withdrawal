"""Check the finite examples as encoded by the three TikZ data tables."""
from pathlib import Path
import re
import resource
import time

start = time.monotonic()
if not __debug__:
    raise SystemExit("Run with assertions enabled.")
root = Path("/figures")
if not root.is_dir():
    root = Path(__file__).resolve().parent / "figures"
cycles, window, slots = [
    (root / (file + ".tex")).read_text()
    for file in ("allowance-cycle", "registration-window", "handover-slots")
]


def macro(text, key):
    return re.search(r"\\def\\" + key + r"\{([^}]*)\}", text)[1]


def numbers(s):
    seq = [int(i) for i in s.split(",")]
    assert seq == sorted(set(seq))
    return set(seq)


def gaps(pool):
    p = sorted(pool)
    return [b-a for a, b in zip(p, p[1:]+[p[0]+n])]


n, g, k = 15, 5, 7
R = set(range(n))
U, V, O = [numbers(macro(cycles, key)) for key in ("membersU", "membersV", "outside")]
assert U == {0, 1, 5, 6, 10, 11} and V == {2, 3, 7, 8, 12, 13} and O == R-U-V
i = int(macro(cycles, "requester"))
assert i == 1 and "90-24*" in cycles
# Generate break sets from the direction of the edges in Section 2.
Z = {e: {(e+d) % n for d in range(1, n, 2)} for e in R}
E = {a: {e for e in R if a in Z[e]} for a in R}
assert E[i] == {0, 3, 5, 7, 9, 11, 13} and 1 in Z[9] and 0 not in Z[9]
windows = [{(j+d) % n for d in range(g)} for j in range(n)]


def tests(pool):
    choices = [E[a] & pool for a in range(n)]
    counts = [len(c) for c in choices]
    misses = {(a, j) for a, c in enumerate(choices)
              for j, block in enumerate(windows) if not c & block}
    assert {a for a, _ in misses} == {a for a, c in enumerate(choices) if max(gaps(c)) > g}
    finite = g*min(counts) >= n
    bound = (str(4*k+1) if not misses else "finite, above 29") if finite else r"\infty"
    return choices[i], set(counts), bound, misses


panels = re.findall(r"\\panel\{\d+\}\{([^}]+)\}\{([^}]+)\}\{(\d+)\}\{([^}]+)\}", cycles)
assert [p[0] for p in panels] == ["Neither rule", "$U$ alone", "Both rules"]
for (rule, shown, num, value), pool, expected in zip(panels, [R, R-U, O], [{7}, {4, 5}, {1, 2}]):
    A, counts, bound, misses = tests(pool)
    assert numbers(shown) == A and int(num) == len(A)
    assert value == bound and counts == expected
    print("Fig. 1", rule, sorted(A), "B* =", bound, "misses =", len(misses))
assert tests(R-V)[1:3] == ({4, 5}, "29")

j = int(macro(window, "firstpos"))
assert j == 4 and int(macro(window, "lastpos")) == j+g-1
rows = re.findall(r"\\rowdata\{\d+\}\{([^}]+)\}\{([^}]+)\}\{(\d+)\}", window)
assert [numbers(x[0]) for x in rows] == [{0, 10, 11}, {0, 5, 10}]
pools = []
for t, (reg, shown, ell) in enumerate(rows):
    pool = O | numbers(reg) | {3, 8, 13}
    pools.append(pool)
    A, _, bound, misses = tests(pool)
    assert len(pool & U) == len(pool & V) == 3
    assert A == numbers(shown) and len(A) == 5
    assert max(gaps(A)) == int(ell) == [6, 4][t]
    assert windows[j] & A == [set(), {5}][t]
    assert bound == ["finite, above 29", "29"][t]
    assert ((1, j) in misses) == (t == 0)
    print("Fig. 2", sorted(A), "gaps =", gaps(A), "B* =", bound, "misses =", len(misses))
# The seven-name witness in the paper omits the shared volunteer 8.
shared = pools[0] & pools[1]
assert shared == {0, 3, 4, 8, 9, 10, 13, 14}
common = shared - {8}
assert common == {0, 3, 4, 9, 10, 13, 14}
assert gaps(common) == [3, 1, 5, 1, 3, 1, 1] and min(tests(common)[1]) >= 3
print("Fig. 2 seven-name subset", sorted(common), "gaps =", gaps(common))
# These are three examples of slot allocation, not a time series.
rosters = [line.strip() for line in slots.splitlines() if line.strip().startswith(r"\roster{")]
workers = re.findall(r"\\shift\{\d+\}\{([ABC])\}\{#\d\}", slots)
assert workers == ["A", "B", "C"] and len(rosters) == 3
assert r"\newcommand{\normal}{\splitshift{own}}" in slots
assert r"\splitshift{new}" in slots and r"\node at (22.5,0) {new}" in slots
match = re.compile(r"\\roster\{\d+\}\{([^}]+)\}" +
                   r"\{(\\normal|\\twonew|\\handover\{[ABC]\})\}"*3 + r"\{(\d+)\}")
totals, returned = [], []
for index, line in enumerate(rosters):
    date, *assignments, total = match.fullmatch(line).groups()
    assert date == ["Ordinary date", "Low date", "Double date"][index]
    own, new, transfers, doubles = 0, 0, [], []
    for worker, role in zip(workers, assignments):
        if role == r"\normal":
            own += 1
            new += 1
        elif role == r"\twonew":
            new += 2
            doubles.append(worker)
        else:
            source = role[-2]
            assert worker != source
            transfers.append((source, worker))
    assert new + own + 2*len(transfers) == 6
    assert new == int(total) == [3, 2, 3][index]
    assert doubles == (["A"] if index == 2 else [])
    assert transfers == [[], [("B", "A")], [("A", "B")]][index]
    if doubles:
        assert doubles == [transfers[0][0]]
    returned.extend(transfers)
    totals.append(new)
    print("Fig. 3", date, "new =", new, "own =", own, "handover =", transfers)
assert sum(totals[1:]) == 2*3-1 and len(returned) == 2
print("Passed. Each pool tested for 15 readers x 15 cyclic windows, including wraparound.")
print("Elapsed seconds", round(time.monotonic()-start, 4),
      "peak RSS KiB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
