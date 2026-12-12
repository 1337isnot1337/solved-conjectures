"""Finite stress tests for the auxiliary elements in the lower bound."""

from itertools import combinations_with_replacement as pairs
from random import Random


def sums(a):
    return {x + y for x, y in pairs(a, 2)}


def trial(q, seed):
    rng = Random(seed)
    b, c = 0, 1
    r = pow(2, -1, q)
    marks = {b, 2}
    old = {b, 2}

    def unique(a):
        return all(not ({x + y for y in a} & sums(a - {x})) for x in marks)

    # The first instance covers every residue. The others test local
    # configurations with repeated old residues and a shorter list of labels.
    residues = range(1, q) if q == 7 else (c, r, r, q - 1)
    for i in residues:
        if i in marks:
            continue
        y = i
        while y in old or not unique(old | {y}):
            y += q
        old.add(y)
    prefix = {j * q + c for j in range(200, 209)}
    assert unique(old | prefix)
    if q == 7:
        assert {x % q for x in old} == set(range(q))

    def choose(residue, lo, hi):
        x = rng.randrange(lo, hi)
        return x + (residue - x) % q

    scale = 10**30
    n = choose(b + 3 * c, scale**2, 2 * scale**2)
    spares = {p: choose(p, scale, 2 * scale) for p in sorted(old - {b})}
    d = old | set(spares.values())
    z = choose(2 * c - r, scale, 2 * scale)
    g = d | {z}
    mates = set()
    for y in sorted(d - {b}):
        if y % q == c:
            continue
        allowed = [i for i in range(q) if {i, (3 * c - y - i) % q}.isdisjoint({b, c, r})]
        u = choose(rng.choice(allowed), 45 * n // 100, 49 * n // 100)
        v = n - b - y - u
        g.update((u, v))
        mates.add((u, v))

    def eligible(x, y):
        return (x + y) % q == (b + c) % q and x + y < n and (x, y) not in mates

    plain = [(x, y) for x, y in pairs(sorted(g - {b}), 2) if eligible(x, y)]
    count = 2 * len(plain) + 3
    tags = [choose(r, scale, 2 * scale) for _ in range(count)]
    fixed = g | set(tags)
    added = [n - b - z - t for t in tags]
    repairs = set()
    for u, v in mates:
        y = n - b - u - v
        assert y in d
        repairs.update((b + u + v, b + y + u, b + y + v))
    for t, value in zip(tags, added):
        repairs.update((value + b + z, value + b + t))

    def add_label(total, x, y):
        value = total - x - y
        added.append(value)
        repairs.add(value + x + y)

    for i, (x, y) in enumerate(plain):
        add_label(n + b - x - y, tags[2 * i], tags[2 * i + 1])
    for i, t in enumerate(tags):
        for f in g - {b}:
            if eligible(t, f):
                add_label(n + b - t - f, t, t)
        for j in range(i, count):
            k = (i + 1) % count
            if k == j:
                k = (k + 1) % count
            add_label(n + b - t - tags[j], tags[k], tags[k])

    assert all(a > max(prefix) and a % q == c for a in added)
    a = fixed | prefix | set(added)
    assert len(a) == len(fixed) + len(prefix) + len(added)
    assert {v for v in a if v % q == b} == {b}

    # Test all pair sums up to the largest possible right-hand side.
    # A forbidden four-term sum would have at least two nonordinary terms.
    avoid = {v for v in a - {b} if v % q != c}
    bad = {n - u for u in sums(avoid)}
    unique_at = {x: {x + y for y in a} for x in marks}
    ordered = sorted(a)
    upper = max(n, ordered[-1] + max(marks))
    seen = 0
    for i, x in enumerate(ordered):
        for j in range(i, len(ordered)):
            y = ordered[j]
            s = x + y
            if s > upper:
                break
            seen += 1
            for mark in marks:
                if x != mark and y != mark:
                    assert s not in unique_at[mark]
            if x != b and y != b:
                assert s not in bad

    # For each forbidden pair sum check every required three-term repair
    # where replacing the old representative also meets a forbidden sum.
    assert all(n - x in repairs for x in avoid)
    backed_up = 0
    for h in sums(avoid):
        if h >= n or (h - b - c) % q:
            continue
        for p in old:
            target = n - h + p
            if p != b:
                other = target - spares[p]
                if other > max(prefix) and other not in bad:
                    continue
            assert target in repairs or target - p - b in d
            backed_up += 1
    return len(a), seen, backed_up


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so all checks execute.")
    for modulus in (7, 11, 13, 25):
        print(modulus, trial(modulus, 20261211 + modulus))
