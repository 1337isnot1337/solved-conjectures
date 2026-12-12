"""Verify the four path lists and the boundary dichotomy in eleven.md."""

from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Enable Python assertions")

PORTS = "abcdefghijk"
FIRST = ("aj", "be", "cd", "fi", "gh")
SECOND = ("ab", "ef", "hj")
TARGET = (0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0)


def check_paths(branches, paths, inside):
    pairs = set()
    used = set(branches)
    disk = {frozenset(e) for e in inside}
    for path in paths.split():
        assert len(path) == len(set(path))
        pairs.add(frozenset((path[0], path[-1])))
        assert used.isdisjoint(path[1:-1])
        used.update(path[1:-1])
        parity = 0
        for u, v in zip(path, path[1:]):
            if frozenset((u, v)) not in disk:
                assert (PORTS.index(u) - PORTS.index(v)) % 11 in (5, 6)
                parity ^= 1
        assert parity == 1
    assert len(paths.split()) == 6
    assert pairs == set(map(frozenset, combinations(branches, 2)))


def noncrossing(matching):
    ends = "".join(matching)
    assert len(set(ends)) == len(ends) and set(ends) <= set(PORTS)
    for (x, y), (u, v) in combinations(matching, 2):
        assert x < y and u < v
        assert (x < u < y) == (x < v < y)


def orbit(word):
    return {tuple(word[(i + d*j) % 11] ^ s for j in range(11))
            for i in range(11) for d in (1, -1) for s in (0, 1)}


def check():
    noncrossing(FIRST)
    noncrossing(SECOND + ("cg",))
    noncrossing(SECOND + ("dk",))
    assert "c" < "d" < "g" < "k"
    check_paths("cegj", "cdj chg cifke ebg ej gaj", FIRST)
    check_paths("dehj", "dch difke dj ebh ej hgaj", FIRST)
    tripod = SECOND + ("dz", "gz", "kz")
    check_paths("bfjz", "baf bgz bhj fej fkz jdz", tripod)
    check_paths("aehz", "abh afe agz ejh ekz hcidz", tripod)
    for bit, triple in enumerate(("aeh", "bfj")):
        assert all(TARGET[PORTS.index(v)] == bit for v in triple)

    tests = {tuple((i + d*PORTS.index(v)) % 11 for v in group)
             for group in ("cegj", "dehj") for i in range(11) for d in (1, -1)}
    survivors = {w for w in product((0, 1), repeat=11)
                 if all(len({w[j] for j in t}) == 2 for t in tests)}
    by_count = {}
    for w in survivors:
        odd = sum(w[i] == w[(i+5) % 11] for i in range(11))
        by_count.setdefault(odd, set()).add(w)
    assert set(by_count) == {1, 3}
    assert len(by_count[1]) == 22
    assert by_count[3] == orbit(TARGET) and len(by_count[3]) == 22
    print("All four subdivisions checked. Of 2048 words, 22 have one odd edge")
    print("and 22 have three after the pair tests. The tripod excludes the latter.")


if __name__ == "__main__":
    check()
