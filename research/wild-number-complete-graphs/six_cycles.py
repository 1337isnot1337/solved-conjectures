"""Direct check for the two exchanges on alternating six-cycles.

Run python3 -IB six_cycles.py. The shifts on unused colours are
arbitrary permutations, checked by testing their maps individually.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


prior = run_path(str(Path(__file__).resolve().with_name("prisms.py")))
tests, normal = prior["tests"], cache(prior["normal"])
V, Z = range(34), range(11)
WIN = "edjekdcjhfcigfjfhghgkkaacaiibbdbel"
S, T = (24, 22), (30, 28)
PIVOTS = (24, 27, 30)


def layouts():
    final = [ord(c)-ord("a") for c in WIN]
    assert sorted(final) == [x//3 for x in V]
    swap = tests["swap"]
    left, right = swap(final, *T), swap(final, *S)
    start = swap(left, *S)
    assert start == swap(right, *T)
    assert len({start[i] for i in S+T}) == 4
    return start, left, right, final


PARTS = layouts()
LOSSES = (set(PIVOTS), {30}, {24}, set())


@cache
def exact(m):
    assert all(x != m[x] and m[m[x]] == x for x in V)
    return all((not tests["success"](b, m)) == (m[33] in bad)
               for b, bad in zip(PARTS, LOSSES))


def no_shortcut():
    cuts = [{23, 24, 25, 33}, {29, 30, 31, 33}, {23, 24, 25, 29, 30, 31}]
    for c, side in zip((24, 30, 27), cuts):
        for k in Z:
            assert {normal(2, c-22, k)[x] for x in side} == side
    P = PARTS[0]
    count = 0
    for x, y in combinations(range(33), 2):
        if P[x] != P[y]:
            Q = tests["key"](tests["swap"](P, x, y))
            assert any(set().union(*(b for b in Q if b & side)) == side for side in cuts)
            count += 1
    assert count == 495


def plans(d=1, taken=frozenset()):
    if d == 6:
        yield ()
        return
    for i in (None, *Z):
        pair = set() if i is None else {(i-d) % 11, (i+d) % 11}
        if not taken & pair:
            for rest in plans(d+1, taken | pair):
                yield (i, *rest)


def patch(p):
    rows = {i: list(normal(0, i, i)) for i in set(p) if i is not None}
    rows[11] = list(normal(1, 0, 0))
    for d, i in enumerate(p, 1):
        if i is None:
            continue
        for s in (d, -d):
            a = (i+s) % 11
            for v in (a, 11+s % 11, 22+a):
                rows[i][v], rows[11][v] = rows[11][v], rows[i][v]
    return {i: tuple(m) for i, m in rows.items()}


def regular(m):
    j = m[33]//11
    for v, w in enumerate(m):
        if 33 not in (v, w) and not (v//11 == w//11 == j or len({v//11, w//11, j}) == 3):
            return False
    return True


def component_check():
    # Only the relative difference of the two centres and that
    # of the shifts matter. Check every pair on team zero.
    for a, b in combinations(Z, 2):
        for i, j in combinations(Z, 2):
            m, n = normal(0, a, i), normal(0, b, j)
            unseen = set(V)
            sizes = []
            while unseen:
                v = unseen.pop()
                todo, seen = [v], {v}
                for w in todo:
                    for s in (m[w], n[w]):
                        if s not in seen:
                            seen.add(s)
                            unseen.remove(s)
                            todo.append(s)
                sizes.append(len(seen))
            assert sorted(sizes) == [12, 22]


def verify():
    no_shortcut()
    component_check()
    plain = {normal(j, i, k) for j, i, k in product(range(3), Z, Z)}
    assert len(plain) == 363 and all(map(exact, plain))
    counts, first = Counter(), Counter()
    centres = {(0, 2, 6, 9, 1), (0, 4, 1, 7, 2),
               (0, 7, 10, 4, 9), (0, 9, 5, 2, 10)}
    all_new = set()
    default = [normal(j, i, i) for j in range(3) for i in Z]
    for p in plans():
        k = len(set(p) - {None})
        counts[k] += 1
        pattern = patch(p)
        M = [pattern.get(i, x) for i, x in enumerate(default)]
        tests["proper"](M)
        assert sum(map(regular, M)) == (32-k if k else 33)
        if k == 5:
            assert tuple((i-p[0]) % 11 for i in p) in centres
            assert all(map(exact, pattern.values()))
            all_new.update(pattern.values())
        for shift in Z:
            v = tuple(None if i is None else (i+shift) % 11 for i in p)
            if all(map(exact, patch(v).values())):
                first[shift] += 1
                break
        else:
            raise AssertionError(p)
    assert len(all_new) == 99 and len(plain | all_new) == 462
    assert [counts[k] for k in range(6)] == [1, 341, 1980, 3300, 1430, 44]
    assert first == {0: 6712, 1: 363, 2: 21}
    print("All 462 matching tests and 495 single exchanges passed")
    print("First successful translation in all 7096 plans", dict(sorted(first.items())))
    total = sum(v*factorial(11-k) for k, v in counts.items())*factorial(10)*factorial(11)
    last = counts[5]*factorial(6)*factorial(10)*factorial(11)
    assert (total, last) == (309419316461548339200000, 4588850656051200000)
    print("Labelled factorizations up to colour names", total, "including", last,
          "with exactly 27 regular colours")


if __name__ == "__main__":
    verify()
