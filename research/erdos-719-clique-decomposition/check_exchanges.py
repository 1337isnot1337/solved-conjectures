"""Small exact checks for EXCHANGES.md. Python 3, no dependencies.

Enumerate induced four-vertex paths up to fixing the first three vertices.
For each path determine how many triples suffice to hit every four-set
meeting all its maximum independent sets in the conflict graph.
"""

from functools import lru_cache
from itertools import combinations


def read(word):
    return frozenset(map(int, word))


def name(points):
    return "".join(map(str, sorted(points)))


def faces(member):
    return [member - {x} for x in sorted(member)]


def touch(a, b):
    return len(a & b) >= 3


def independent(family):
    return all(not touch(x, y) for x, y in combinations(family, 2))


def induced_path(path):
    return all(touch(path[i], path[j]) == (j == i + 1)
               for i, j in combinations(range(len(path)), 2))


def obligations(path):
    """Compute the finite obligations after forcing all common triples."""
    d = len(path) // 2
    assert induced_path(path)
    options = [p for p in combinations(path, d) if independent(p)]
    assert len(options) == d + 1
    forced = set.intersection(*[
        {f for x in p for f in faces(x)} for p in options
    ])
    assert forced == {path[2*i] & path[2*i+1] for i in range(d)}
    ground = sorted(frozenset.union(*path))
    extra = []
    for points in combinations(ground, 4):
        x = frozenset(points)
        if any(t <= x for t in forced):
            continue
        if all(any(touch(x, y) for y in p) for p in options):
            extra.append(x)
    return forced, extra


def minimum(targets):
    """Exact set cover by branching on the first uncovered member."""
    @lru_cache(None)
    def size(rest):
        if not rest:
            return 0
        return 1 + min(size(tuple(x for x in rest if not f <= x))
                       for f in faces(rest[0]))
    return size(tuple(targets))


def check():
    prefix = tuple(map(read, ("0123", "0124", "0145")))
    certificates = {
        "1345": "012 145 034 135 234",
        "1456": "012 145 014 056 234",
        "0345": "012 045 134 035 234",
        "0456": "012 045 014 156 234",
        "0156": "012 015 134 016 234 456",
    }
    endings = set()
    for last in map(frozenset, combinations(range(7), 4)):
        path = prefix + (last,)
        if last in prefix or not induced_path(path):
            continue
        key = name(last)
        endings.add(key)
        forced, extra = obligations(path)
        cert = set(map(read, certificates[key].split()))
        assert all(len(t) == 3 for t in cert)
        assert forced <= cert
        assert all(any(t <= x for t in cert) for x in extra)
        assert len(forced) + minimum(extra) == len(cert)
        print(key, "further obligations", len(extra), "minimum", len(cert))
    assert endings == set(certificates)

    path = prefix + tuple(map(read, ("0156", "1567", "1357")))
    forced, extra = obligations(path)
    assert len(extra) == 14
    assert len(forced) + minimum(extra) == 10
    assert all(minimum([y for y in extra if y != x]) == 6 for x in extra)
    packing = tuple(map(read, ("0123", "0156", "1345", "1367")))
    assert set(packing) <= set(path).union(extra) and independent(packing)
    print("Six-member path: 3 forced triples, 14 further obligations, minimum 10.")
    print("The unrestricted obligation family admits a packing of four.")


if __name__ == "__main__":
    check()
