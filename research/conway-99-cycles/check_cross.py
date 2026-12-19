"""Exact cross-root extension certificate. See CROSS.md and cross.txt."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from check_joint import add, cycles, isomorphisms, slack, valid


def delete(g, *removed):
    keep = [i for i in range(len(g)) if i not in removed]
    return tuple(sum(((g[i] >> j) & 1) << k for k, j in enumerate(keep)) for i in keep)


def signature(g):
    return sorted((x.bit_count(), tuple(sorted(y.bit_count() for j, y in enumerate(g)
                                                if x >> j & 1))) for x in g)


def match(g, graphs):
    key = signature(g)
    return next((i for i, h in graphs.items() if signature(h) == key
                 and isomorphisms(g, h)), None)


def path_overlap(g):
    for p in cycles(g, 5):
        for q in cycles(g, 6):
            shared = p & q
            if shared.bit_count() == 4 and sorted((v & shared).bit_count()
                    for i, v in enumerate(g) if shared >> i & 1) == [1, 1, 2, 2]:
                return True
    return False


def candidates(g):
    triples = []
    for t in combinations(range(10), 3):
        mask = sum(1 << j for j in t)
        h = add(g, mask)
        if valid(h) and slack(h) >= 0:
            triples.append(mask)
            yield h
    for x, y in combinations(triples, 2):
        u = add(add(g, x), y)
        if valid(u) and slack(u) >= 0 and all(slack(delete(u, i)) >= 0 for i in range(12)):
            yield u


def check(filename=None):
    records, tests = Path(__file__).with_name("cross.txt").read_text().strip().split("\n\n")
    roots, children, counts, prices = {}, {}, {}, Counter()
    order = {48227: 1, 48261: 2}
    for line in records.splitlines():
        i, x, price, *g = map(int, line.split())
        n = 10 if i in order else 11
        graphs = roots if n == 10 else children
        assert i not in counts and len(g) == n and min(x, price) >= 0
        assert valid(g) and slack(g) >= 0 and match(g, graphs) is None
        assert sum(v.bit_count() for v in g) == 6*n - 24
        graphs[i], counts[i], prices[i] = tuple(g), x, price
    assert roots.keys() == order.keys() and all(not prices[i] for i in roots)
    if filename:
        raw = Path(filename).read_bytes()
        assert sha256(raw).hexdigest() in {
            "5478ea60dba4742009c41cc2e61341ac79d510481acdb616f23909442e7be1ed",
            "b8db765004d8898ce558bbbc4bb378be109aa2341a0fa3566548787bd4a7998a",
        }
        values = list(map(int, raw.split()))
        assert len(values) == 512601 and all(values[i] == x for i, x in counts.items())

    pairs, demands, coeff = {}, {}, Counter(prices)
    for r, g in roots.items():
        assert path_overlap(g)
        mask_counts = Counter()
        for u in candidates(g):
            if len(u) == 11:
                i = match(u, children)
                assert i is not None
                mask_counts[i] += 1
            elif match(u, pairs) is None:
                pairs[len(pairs)] = u
        mult = Counter()
        for i, h in children.items():
            mult[i] = sum(match(delete(h, j), roots) == r for j, v in enumerate(h)
                          if v.bit_count() == 3)
            assert mult[i]*isomorphisms(g, g) == mask_counts[i]*isomorphisms(h, h)
            coeff[i] -= order[r]*mult[i]
        coeff[r] += order[r]
        mass = sum(m*counts[i] for i, m in mult.items())
        demands[r] = mass-counts[r]
        print("root", r, "copies", counts[r], "triple contacts", mass, "demand", demands[r])

    coverage, usage = {}, {}
    for k, u in pairs.items():
        sites = [i for i, v in enumerate(u) if v.bit_count() == 3]
        b = Counter(match(delete(u, i), children) for i in sites)
        a = Counter(match(delete(u, i, j), roots) for i, j in combinations(sites, 2)
                    if not u[i] >> j & 1)
        assert None not in b
        coverage[k], usage[k] = a, b
        assert sum(order[r]*a[r] for r in roots) <= sum(prices[i]*m for i, m in b.items())
    left = sum(order[r]*demands[r] for r in roots)
    right = sum(prices[i]*counts[i] for i in children)
    print("pair types", len(pairs), "child types", len(children), "weighted demand", left,
          "capacity", right)
    assert (len(pairs), len(children), left, right) == (45, 43, 123, 121)
    row = list(map(int, Path(__file__).with_name("cross.cuts").read_text().split()))
    assert len(row) % 2 == 0 and dict(zip(row[::2], row[1::2])) == {i: x for i, x in coeff.items() if x}
    assert sum(c*counts[i] for i, c in coeff.items()) == right - left < 0

    # Each root on its own admits an integral packing satisfying its lower
    # bound and all 43 capacities. These are not graph constructions.
    scenarios = defaultdict(Counter)
    for line in tests.splitlines():
        r, value, *u = map(int, line.split())
        k = match(u, pairs)
        assert k is not None and r in order and value > 0 and coverage[k][r] > 0
        scenarios[r][k] += value
    for r in roots:
        z = scenarios[r]
        assert sum(coverage[k][r]*v for k, v in z.items()) == demands[r]
        assert all(sum(usage[k][i]*v for k, v in z.items()) <= counts[i] for i in children)
        print("separate packing", r, "checked", len(z), "positive entries")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check(*sys.argv[1:])
