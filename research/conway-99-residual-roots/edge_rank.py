"""Exact replay for the edge contact matrix at primes >= 7.

Run in the source directory with Python 3.12 and a C++17 compiler.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def partitions(n, cap=6):
    if not n:
        yield ()
    for m in range(min(n, cap), 0, -1):
        for tail in partitions(n - m, m):
            yield (m,) + tail


def primes(eigenvalue):
    a, b = 2, eigenvalue
    result = set()
    for length in range(1, 25):
        a, b = b, eigenvalue * b - a
        if length % 4:
            continue
        det = a - 2
        k = 2
        while k * k <= det:
            if det % k == 0:
                result.add(k)
            while det % k == 0:
                det //= k
            k += 1
        if det > 1:
            result.add(det)
    return sorted(p for p in result if p >= 7)


def labels(part):
    m, n, blocks = [], [], []
    for size in part:
        base = len(m)
        length = 2 * size
        blocks.append(range(base, base + length))
        for i in range(length):
            m.append(base + (i ^ 1))
            n.append(base + (((i + 1) ^ 1) - 1) % length)
    return m, n, blocks


@cache
def cycle(p, eigenvalue, length):
    # X0 X1 Y1 Y2 X2 X3 Y3 ... Y0. Iterate every initial pair when
    # the recurrence can close, including the zero sequence.
    a, b = 2, eigenvalue
    for _ in range(length):
        a, b = b, (eigenvalue * b - a) % p
    if a != 2:
        return [(0,) * length]
    result = []
    for x, y in product(range(p), repeat=2):
        row = [x, y]
        for _ in range(length):
            row.append((eigenvalue * row[-1] - row[-2]) % p)
        if row[-2:] == [x, y]:
            result.append(tuple(row[:-2]))
    return result


def words(p, eigenvalue, part):
    for blocks in product(*(cycle(p, eigenvalue, 4 * m) for m in part)):
        if next((v for row in blocks for v in row if v), 0) != 1:
            continue
        x, y = [], []
        for row in blocks:
            for i in range(len(row) // 2):
                x.append(row[2 * i - i % 2])
                y.append(row[2 * i - 1 + i % 2])
        yield x, y


def canonical(p, x, y, blocks):
    # Scaling, optional interchange of the two roots, permutations of
    # equal components and dihedral maps on their cross-matched indices.
    variants = []
    for swap, scale in product((0, 1), range(1, p)):
        first, second = (y, x) if swap else (x, y)
        parts = []
        for block in blocks:
            candidates = []
            for start in range(len(block)):
                step = 1 - 2 * ((start + swap) % 2)
                perm = [block[(start + step * i) % len(block)] for i in range(len(block))]
                candidates.append(tuple(scale * t[j] % p for t in (first, second) for j in perm))
            parts.append(min(candidates))
        variants.append(tuple(sorted(parts)))
    return min(variants)


@cache
def split(p, values, sums):
    if not sums:
        return not values
    for i, x in enumerate(values):
        if i and values[i - 1] == x:
            continue
        y = (-sums[0] - x) % p
        if y >= x and y in values[i + 1:]:
            j = values.index(y, i + 1)
            if split(p, values[:i] + values[i + 1:j] + values[j + 1:], sums[1:]):
                return True
    return False


def row_test(p, x, y, m, n):
    for i in range(12):
        available = Counter(y + y)
        for j in (i, m[i], n[i]):
            available[y[j]] -= 1
        available[-x[i] % p] -= 1  # singleton
        if min(available.values()) < 0:
            return False
        sums = sorted((x[i] + x[j]) % p for j in range(12) if j not in (i, m[i]))
        if not split(p, tuple(sorted(available.elements())), tuple(sums)):
            return False
    return True


def screen(p, x, y, m, n):
    z = x + y
    dz = [x[j] for j in m] + [y[j] for j in n]
    dz = [u + v for u, v in zip(dz, y + x)]
    norm = sum(12*u*u - u*v - v*v for u, v in zip(z, dz))
    norm += 2 * sum(z)**2 - sum(x)**2 - sum(y)**2
    if norm % (p * p):
        return False
    if sorted(x) != sorted(-a % p for a in y):
        return False
    left = sorted((x[i] + x[j]) % p for i, j in enumerate(m))
    right = sorted((-y[i] - y[j]) % p for i, j in enumerate(n))
    return left == right and row_test(p, x, y, m, n) and row_test(p, y, x, n, m)


def pairs(m):
    return [frozenset((i, j)) for i in range(12) for j in range(i, 12) if m[i] != j]


def contacts(p, x, y, m, n, match):
    assert sorted(match) == list(range(72))
    px, py = pairs(m), pairs(n)
    counts = Counter()
    cols = []
    for left, k in zip(px, match):
        right = py[k]
        assert len(left) == len(right)
        assert (sum(x[i] for i in left) + sum(y[i] for i in right)) % p == 0
        counts.update(product(left, right))
        cols.append(left | {12+j for j in right} | ({24} if len(left) == 1 else set()))
    for i, j in product(range(12), repeat=2):
        assert counts[i, j] == 2 - (i == j) - (m[i] == j) - (n[i] == j)
    return sorted(cols, key=len)  # high-degree points first


def row_options(cols, m, n, i):
    source = cols[i]
    quota = [2 - (k in source) for k in range(25)]
    for k in source:
        if k < 12:
            quota[m[k]] -= 1
            quota[12+k] -= 1
        elif k < 24:
            quota[12+n[k-12]] -= 1
            quota[k-12] -= 1
    if min(quota) < 0:
        return
    incident = [sum(1 << j for j, c in enumerate(cols) if k in c) for k in range(25)]
    # Two labels already sharing two boundary sites cannot share a neighbor.
    bad = [sum(1 << j for j, c in enumerate(cols) if len(c & d) >= 2) for d in cols]
    available = (1 << 72) - 1
    for k, need in enumerate(quota):
        if not need:
            available &= ~incident[k]
    available &= ~bad[i]

    def recurse(pool, taken):
        pick, best = None, 10000
        for k, need in enumerate(quota):
            if need:
                count = (pool & incident[k]).bit_count()
                if count < need:
                    return
                cost = count if need == 1 else count * (count - 1) // 2
                if cost < best:
                    pick, best = k, cost
        if pick is None:
            yield taken
            return
        choices = pool & incident[pick]
        indices = []
        while choices:
            bit = choices & -choices
            indices.append(bit.bit_length() - 1)
            choices ^= bit
        for candidates in combinations(indices, quota[pick]):
            remain, selected = pool, taken
            changed = []
            for j in candidates:
                if not (remain >> j) & 1:
                    break
                selected |= 1 << j
                remain &= ~bad[j]
                for k in cols[j]:
                    changed.append(k)
                    quota[k] -= 1
                    if not quota[k]:
                        remain &= ~incident[k]
            else:
                yield from recurse(remain, selected)
            for k in changed:
                quota[k] += 1

    yield from recurse(available, 0)


def reject(cols, m, n):
    # Only use the sixty low-degree rows. An empty list or a conflicting
    # pair of forced rows suffices. No assumption that such witnesses exist.
    forced = {}
    for i in range(12, 72):
        options = list(row_options(cols, m, n, i))
        if not options:
            return "empty"
        if len(options) == 1:
            forced[i] = options[0]
    for (i, a), (j, b) in combinations(forced.items(), 2):
        edge = (a >> j) & 1
        if edge != ((b >> i) & 1) or edge + (a & b).bit_count() + len(cols[i] & cols[j]) != 2:
            return "pair"
    raise AssertionError("surviving contact design")


def check(program):
    results = Counter()
    for value in (3, -4):
        pp = primes(value)
        print("eigenvalue", value, "primes", pp, flush=True)
        for p in pp:
            if value == -4 and p == 7:
                continue  # same residue as 3
            for part in partitions(6):
                m, n, blocks = labels(part)
                reps = {}
                count = 0
                for x, y in words(p, value, part):
                    if screen(p, x, y, m, n):
                        count += 1
                        reps.setdefault(canonical(p, x, y, blocks), (x, y))
                split.cache_clear()
                if not reps:
                    continue
                print(p, part, count, "projective words in", len(reps), "orbits", flush=True)
                for x, y in reps.values():
                    data = " ".join(map(str, [p] + x + y + m + n))
                    out = check_output([program], input=data, text=True)
                    for line in out.splitlines():
                        match = list(map(int, line.split()))
                        kind = reject(contacts(p, x, y, m, n, match), m, n)
                        results[p, kind] += 1
    print("exclusions", results)
    assert results == {(7, "empty"): 6, (7, "pair"): 2, (13, "empty"): 1}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without Python optimization")
    with TemporaryDirectory() as temp:
        binary = Path(temp) / "cover"
        run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "cross_cover.cpp", "-o", binary], check=True)
        check(binary)
