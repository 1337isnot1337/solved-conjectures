"""Small exact tests of the greedy rejection argument. Standard library only."""

from collections import defaultdict
from itertools import accumulate, combinations


def build(n, seed):
    """Grow by testing all new interval sums directly against old ones."""
    marks = list(accumulate(seed, initial=0))
    sums = {}
    witnesses = {}
    for j in range(1, n + 1):
        if j >= len(marks):
            x = marks[-1] - marks[-2] + 1
            while True:
                new = marks[-1] + x
                for k in range(len(marks)):
                    old = sums.get(new - marks[k])
                    if old is None:
                        continue
                    i, l = old
                    key = i, min(l, k), max(l, k)
                    assert key not in witnesses
                    witnesses[key] = (j, x)
                    x += 1
                    break
                else:
                    marks.append(new)
                    break
        for i in range(j):
            value = marks[j] - marks[i]
            assert value > 0 and value not in sums
            sums[value] = i, j
    return marks, witnesses


def check(n, seed, h):
    b, rejected = build(n, seed)
    a = [0] + [y - x for x, y in zip(b, b[1:])]
    assert all(x < y for x, y in zip(a, a[1:]))
    assert len(rejected) == a[-1] - seed[-1] - n + len(seed)
    assert len({x for t, x in rejected.values()}) == len(rejected)
    fixed_length = set()
    lines = defaultdict(list)
    directions = defaultdict(set)
    for triple, (t, x) in rejected.items():
        i, j, k = triple
        assert i < j <= k < t
        assert a[t-1] < x < a[t]
        assert b[t-1] + x == b[j] + b[k] - b[i]
        key = i, j, t-k
        assert key not in fixed_length
        fixed_length.add(key)
        if b[t-1] <= 2 * n**3:
            continue
        assert a[k] > n**2 and a[t] - a[t-1] <= n**2
        if a[j] > n**2:
            lines[1, i, k].append(triple)
            lines[2, i, j].append(triple)
    pairs = 0
    for (coord, _, _), members in lines.items():
        members.sort()
        for v, w in combinations(members, 2):
            z, q = v[coord], w[coord]-v[coord]
            if q > h:
                continue
            t, x = rejected[v]
            p = rejected[w][0] - t
            assert 1 <= p <= q
            assert p*x <= b[z+q]-b[z] <= p*(x+3*h*n**2)
            directions[v].add(coord)
            pairs += 1
    return a[-1], len(rejected), pairs, sum(len(v) == 2 for v in directions.values())


if __name__ == "__main__":
    print("last term, rejections, neighbor pairs, two-direction triples")
    print("least-choice", check(150, [1], 8))
    # Three consecutive groups sum to 3L, L+2, L+3. With final term L-2
    # the first rejection has two forward neighbors, one in each direction.
    L = 12000
    seed = [L//4 + 6*i*i - 253 for i in range(12)]
    seed += [L//3-17, L//3-3, L//3+22, L//2-11, L//2+14, L-2]
    result = check(20, seed, 3)
    assert result[-1] > 0
    print("high seed", result)
