"""Check the cycle overlap certificates in joint.txt with exact integer arithmetic."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys


def valid(g):
    n = len(g)
    return (all(0 <= x < 1 << n and not x >> i & 1 for i, x in enumerate(g))
            and all((g[i] >> j & 1) == (g[j] >> i & 1)
                    and (g[i] & g[j]).bit_count() + (g[i] >> j & 1) <= 2
                    for i, j in combinations(range(n), 2)))


def slack(g):
    n = len(g)
    return 2*(99 + n*(n-16)) - sum(v.bit_count()*(v.bit_count()-2) for v in g)


def add(g, mask):
    return tuple(v | ((mask >> i & 1) << len(g)) for i, v in enumerate(g)) + (mask,)


def isomorphisms(g, h):
    """Count all bijections, also for graphs with repeated vertex degrees."""
    assert len(g) == len(h)
    image = {}
    n = len(g)
    candidates = [[j for j, v in enumerate(h) if v.bit_count() == u.bit_count()] for u in g]
    order = sorted(range(n), key=lambda i: len(candidates[i]))

    def visit(depth):
        if depth == n:
            return 1
        i = order[depth]
        total = 0
        for j in candidates[i]:
            if j in image.values():
                continue
            if all((g[i] >> u & 1) == (h[j] >> v & 1) for u, v in image.items()):
                image[i] = j
                total += visit(depth + 1)
                del image[i]
        return total

    return visit(0)


def cycles(g, size):
    # A 2-regular graph on six sites might instead be two triangles.
    for sites in combinations(range(len(g)), size):
        mask = sum(1 << i for i in sites)
        if all((g[i] & mask).bit_count() == 2 for i in sites):
            if not any((g[i] >> j & 1) and g[i] & g[j] & mask
                       for i, j in combinations(sites, 2)):
                yield mask


def check(filename=None):
    records, tests = Path(__file__).with_name("joint.txt").read_text().strip().split("\n\n")
    graphs, counts, aut = {}, {}, {}
    for line in records.splitlines():
        i, x, *g = map(int, line.split())
        assert i not in graphs and x >= 0 and valid(g)
        graphs[i], counts[i] = tuple(g), x
        aut[i] = isomorphisms(g, g)
        assert aut[i] > 0 and (x == 0 or slack(g) >= 0)
    if filename:
        raw = Path(filename).read_bytes()
        assert sha256(raw).hexdigest() in {
            "5478ea60dba4742009c41cc2e61341ac79d510481acdb616f23909442e7be1ed",
            "b8db765004d8898ce558bbbc4bb378be109aa2341a0fa3566548787bd4a7998a",
        }
        values = list(map(int, raw.split()))
        assert len(values) == 512601 and all(values[i] == x for i, x in counts.items())
    pairs = 0
    results = []
    cuts = Path(__file__).with_name("all16.cuts").read_text().splitlines()
    for line, cut in zip(tests.splitlines(), cuts, strict=True):
        index, cap, *parts = line.split()
        i, cap = int(index), int(cap)
        g = graphs[i]
        assert len(g) == 10 and cap in (1, 2)
        assert any((p & q).bit_count() == 4 for p in cycles(g, 5) for q in cycles(g, 6))
        support = set()
        row = Counter({i: cap*aut[i]})
        total = 0
        for part in parts:
            mask, j = map(int, part.split(":"))
            assert 0 <= mask < 1024 and mask.bit_count() >= 3 and mask not in support
            support.add(mask)
            assert isomorphisms(add(g, mask), graphs[j]) == aut[j]
            total += aut[j]*counts[j]
            row[j] -= aut[j]
        entries = list(map(int, cut.split()))
        assert len(entries) == 2*len(row)
        assert dict(zip(entries[::2], entries[1::2])) == dict(row)
        if cap == 1:
            for a, b in combinations(support, 2):
                for edge in (0, 1):
                    extension = add(add(g, a), b + 1024*edge)
                    assert not valid(extension) or slack(extension) < 0
                pairs += 1
        else:
            assert sum(v.bit_count() for v in g) == 36
            assert support == {m for m in range(1024) if m.bit_count() >= 3 and valid(add(g, m))}
            assert 5*4*2 + 5*5*3 + 3*3 > 2*(99 + 13*(13-16))
        bound = cap*aut[i]*counts[i]
        assert total > bound
        results.append((i, total, bound))
        print(i, "needs", total, "capacity", bound, "excess", total-bound)
    assert len(graphs) == 88 and pairs == 157 and len(results) == 16
    assert (48215, 169, 142) in results and (48610, 130, 126) in results
    print("Checked", len(graphs), "types,", pairs, "mask pairs and", len(results), "inequalities")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check(*sys.argv[1:])
