"""Check origin schedules and proposed layouts without Lean.

Run python3 -IB sectors.py in this directory.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import re


if not __debug__:
    raise RuntimeError("Assertions must be enabled")

Z = range(11)
J = range(3)
HERE = Path(__file__).resolve().parent


def orthomorphisms():
    """All b with b(0)=0 and b(t), b(t)-t both permuting the residues."""
    def visit(start, left, differences):
        if not left:
            yield tuple(start)
        for y in left:
            d = (y-len(start)) % 11
            if d in differences:
                yield from visit(start+[y], left-{y}, differences-{d})

    yield from visit([0], set(Z)-{0}, set(Z)-{0})


def schedules():
    # For a given b, remove every c on which two differences agree.
    rows = list(orthomorphisms())
    assert len(rows) == len(set(rows)) == 3441
    columns = list(combinations(Z, 2))
    forbidden = [[0]*11 for _ in columns]
    for k, c in enumerate(rows):
        for f, (i, j) in zip(forbidden, columns):
            f[(c[j]-c[i]) % 11] |= 1 << k
    for b in rows:
        options = (1 << len(rows)) - 1
        for f, (i, j) in zip(forbidden, columns):
            options &= ~f[(b[j]-b[i]) % 11]
        while options:
            bit = options & -options
            options -= bit
            c = rows[bit.bit_length()-1]
            yield tuple(zip(Z, b, c))


def orbit(V):
    for team, centre, step in product(permutations(J), V, range(1, 11)):
        yield tuple(sorted(tuple((v[k]-centre[k])*step % 11 for k in team) for v in V))


def unpack(word):
    z = int(word, 16)
    assert z >> 198 == 0
    out = [(z >> (6*i)) % 64 for i in range(33)]
    assert sorted(out) == list(range(33))
    return out


def records():
    for n in range(5, 31, 5):
        data = (HERE / f"WildSectorData{n}.lean").read_text(encoding="utf8")
        for j in range(n-4, n+1):
            p = data.split(f"def R{j} : List Recipe :=")[1]
            r, v = p.split(f"def V{j} : List Vector3 :=")
            v = v.split(f"theorem works{j} ")[0]
            seats = tuple(tuple(map(int, t)) for t in
                          re.findall(r"\((\d+),(\d+),(\d+)\)", v))
            layouts = []
            for a, b in re.findall(r"\((0x[0-9a-f]+),(0x[0-9a-f]+)\)", r):
                points, positions = unpack(a), unpack(b)
                assert all(points[p] == i for i, p in enumerate(positions))
                layouts.append([p//3 for p in positions]+[11])
            assert len(layouts) in (1, 34)
            yield j, seats, layouts


def edges(v, d, j):
    def point(k, z):
        return 11*(k % 3) + (v[k % 3]+z) % 11

    yield point(j, d), point(j, -d) if d else 33
    for z in ((d, -d) if d else (0,)):
        yield point(j+1, z), point(j+2, z)


def columns(v):
    steps = [[list(edges(v, d, j)) for j in J] for d in range(6)]
    support = set()
    for selected in product(*steps):
        pairs = tuple(e for row in selected for e in row)
        assert sorted(y for edge in pairs for y in edge) == list(range(34))
        unordered = frozenset(tuple(sorted(edge)) for edge in pairs)
        assert unordered not in support
        support.add(unordered)
        yield pairs
    assert len(support) == 729


def connected(L, pairs):
    # Compute the component of the singleton among the twelve contracted vertices.
    nbr = [0]*12
    for x, y in pairs:
        i, j = L[x], L[y]
        nbr[i] |= 1 << j
        nbr[j] |= 1 << i
    seen, todo = 0, 1 << 11
    while todo:
        bit = todo & -todo
        seen |= bit
        todo = (todo | nbr[bit.bit_length()-1]) & ~seen
    return seen == 4095


def main():
    universe = set(schedules())
    assert len(universe) == 2*2016
    count = layouts = tests = failed = single = 0
    for k, origins, choices in records():
        seen = set(orbit(origins))
        assert origins in seen and seen <= universe
        universe -= seen
        single += len(choices) == 1
        count += 1
        layouts += len(choices)
        for v in origins:
            for m in columns(v):
                misses = sum(not connected(p, m) for p in choices)
                assert misses <= int(len(choices) == 34)
                tests += len(choices)
                failed += misses
        print("Schedule", k, "ordered pairs", len(seen), "layouts", len(choices))
    assert not universe and (count, single, layouts) == (30, 13, 591)
    assert (tests, failed) == (591*8019, 23044)
    print("Connectivity tests", tests, "failures", failed)
    lower = 4032*11**2*(6**5-1)**11
    assert lower > 3*10**48
    print("Labelled factorizations up to colour names, lower bound", lower)


if __name__ == "__main__":
    main()
