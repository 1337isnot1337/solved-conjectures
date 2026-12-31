"""Direct check of the fixed two-exchange repair on triangular prisms.

Run python3 -IB prisms.py from this directory. The matching test here
uses graph connectivity. Lean checks the cuts of the contracted graph.
"""
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

tests = run_path(str(Path(__file__).resolve().with_name("circle_switches.py")))
V = range(34)
Z = range(11)
T = range(3)
A = range(1, 11)
START = "caaaggdbbbcdeiifdjeekifhjfkjhkcghl"
S, U = (2, 0), (8, 11)


def normal(j, i, k):
    row = [None]*34
    row[33], row[11*j+i] = 11*j+i, 33
    for r in range(1, 6):
        a, b = 11*j+(i+r) % 11, 11*j+(i-r) % 11
        row[a], row[b] = b, a
    for r in Z:
        b, c = 11*((j+1) % 3)+r, 11*((j+2) % 3)+(r+k) % 11
        row[b], row[c] = c, b
    return tuple(row)


def exceptional(d):
    old = [normal(j, 0, 0) for j in T]
    row = list(old[d[0]])
    for h in range(1, 6):
        for r in (h, 11-h):
            for v in range(r, 33, 11):
                row[v] = old[d[h]][v]
    return tuple(row)


def verify():
    M = [normal(j, i, k) for j, i, k in product(T, A, A)]
    E = {d: exceptional(d) for d in product(T, repeat=6)}
    assert len(set(M) | set(E.values())) == 1029
    P = [ord(c)-ord("a") for c in START]
    assert sorted(P) == [x//3 for x in V]
    swap = tests["swap"]
    L, R = swap(P, *S), swap(P, *U)
    W = swap(L, *U)
    assert W == swap(R, *S) and len({P[v] for v in S+U}) == 4
    expected = [{2, 5, 8}, {8}, {2}, set()]
    for m in M + list(E.values()):
        assert all(x != m[x] and m[m[x]] == x for x in V)
        for block, missing in zip((P, L, R, W), expected):
            assert (not tests["success"](block, m)) == (m[33] in missing)

    # Every single exchange preserves at least one of these three cuts.
    cuts = [{1, 2, 3, 33}, {7, 8, 9, 33}, {1, 2, 3, 7, 8, 9}]
    for c, side in zip((2, 8, 5), cuts):
        for k in A:
            assert {normal(0, c, k)[x] for x in side} == side
    count = 0
    for x, y in combinations(range(33), 2):
        if P[x] != P[y]:
            Q = swap(P, x, y)
            assert any(set().union(*(b for b in tests["key"](Q) if b & u)) == u
                       for u in cuts)
            count += 1
    assert count == 495
    print("Checked", len(M), "regular and", len(E),
          "exceptional matchings across four layouts and", count, "exchanges")

    # Also check the labelled count and all completions for k=i.
    ordinary = [normal(j, i, i) for j in T for i in A]
    count = 0
    for assignments in product(permutations(T), repeat=5):
        extra = [E[j, *(p[j] for p in assignments)] for j in T]
        tests["proper"](ordinary + extra)
        if all(any(p[j] != j for p in assignments) for j in T):
            count += 1
    assert count == 6**5 - 3*2**5 + 2 == 7682
    print("Up to colour names", 6**5*factorial(10)**3,
          "including", count*factorial(10)**3, "with no fixed team")


if __name__ == "__main__":
    verify()
