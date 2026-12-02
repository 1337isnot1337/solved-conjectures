from collections import Counter
from itertools import combinations, combinations_with_replacement


def check(rows, k):
    n = len(rows)
    caps = {}
    for a in range(1, 1 << n):
        ix = [i for i in range(n) if a >> i & 1]
        deg = [sum(bool(rows[i] >> j & 1) for i in ix) for j in range(k)]
        f = sum(min(2, v) for v in deg)
        caps[a] = f
        if f > 2 * len(ix) or any(
            caps[b] <= 2 * b.bit_count() for b in range(1, a) if b & a == b
        ):
            continue
        assert f == 2 * len(ix)
        assert all(
            sum(1 for j, x in enumerate(deg) if x <= 2 and rows[i] >> j & 1) <= 1
            for i in ix
        )
        target = [min(2, x) for x in deg]
        options = [
            list(combinations([j for j in range(k) if rows[i] >> j & 1], 2)) for i in ix
        ]

        def saturate(i, cap):
            if i == len(ix):
                return all(x == 0 for x in cap)
            for x, y in options[i]:
                if cap[x] and cap[y]:
                    c = cap.copy()
                    c[x] -= 1
                    c[y] -= 1
                    if saturate(i + 1, c):
                        return True
            return False

        assert saturate(0, target)
        yield len(ix), deg.count(1)


count = Counter()
families = 0
for k in range(3, 6):
    allowed = [i for i in range(1 << k) if i.bit_count() >= 3]
    for n in range(1, min(k, 4) + 1):
        for rows in combinations_with_replacement(allowed, n):
            families += 1
            count.update(check(rows, k))
print(families, sum(count.values()), sorted(count.items()))
