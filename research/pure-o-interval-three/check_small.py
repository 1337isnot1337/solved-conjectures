"""Verify the first failure by socle degree of the three-variable interval property."""
from itertools import combinations
from math import comb


def require(ok, obj):
    if not ok:
        raise ValueError(obj)


def layer(n):
    return [(i, j, n-i-j) for i in range(n+1) for j in range(n+1-i)]


def shadows(d):
    """Each bit records one degree-(d-1) divisor."""
    bits = {m: 1 << i for i, m in enumerate(layer(d-1))}
    return {t: sum(bit for m, bit in bits.items() if divides(m, t)) for t in layer(d)}


def divides(m, top):
    return m[0] <= top[0] and m[1] <= top[1] and m[2] <= top[2]


def all_profiles(d):
    # Keys are whole sets of immediate divisors, values have bit t for type t.
    possible = {0: 1}
    for mask in shadows(d).values():
        for old, sizes in list(possible.items()):
            key = old | mask
            possible[key] = possible.get(key, 0) | (sizes << 1)
    # All earlier layers are fixed by the immediate divisors.
    step = {i: list(shadows(i).values()) for i in range(1, d)}
    profiles = set()
    for key, sizes in possible.items():
        lower = [0]*d
        for i in range(d-1, 0, -1):
            lower[i] = key.bit_count()
            new = 0
            while key:
                low = key & -key
                new |= step[i][low.bit_length()-1]
                key ^= low
            key = new
        if lower[1] != 3:
            continue
        lower[0] = 1
        while sizes:
            low = sizes & -sizes
            profiles.add(tuple(lower) + (low.bit_length()-1,))
            sizes ^= low
    return profiles


def test_earlier():
    for d in range(2, 7):
        profiles = all_profiles(d)
        require(profiles, d)
        for j in range(2, d+1):
            groups = {}
            for h in profiles:
                groups.setdefault(h[:j]+h[j+1:], set()).add(h[j])
            for prefix, values in groups.items():
                require(max(values)-min(values)+1 == len(values), (j, prefix, values))
        print("degree", d, "distinct profiles", len(profiles), "intervals complete", flush=True)


def direct(d, lower, upper, target, pos):
    # Inspect every top set of the required cardinality, without symmetry reduction.
    bits = {m: 1 << i for i, m in enumerate(layer(d))}
    require(len(bits) == comb(d+2, 2), d)
    tops = list(bits)
    rows = {t: tuple(sum(1 << i for i, m in enumerate(layer(j)) if divides(m, t))
                     for j in range(d)) for t in tops}

    def count(S, j):
        v = 0
        for w in S:
            v |= w[j]
        return v.bit_count()

    t = target[-1]
    for L, sign in ((lower, -1), (upper, 1)):
        require(len(set(L)) == len(L) == t, L)
        chosen = [rows[top] for top in L]
        for i in range(d):
            require(count(chosen, i) == target[i] + (sign if i == pos else 0), (L, i))

    total = 0
    for S in combinations(rows.values(), t):
        total += 1
        for i in range(d-1, 0, -1):
            if count(S, i) != target[i]:
                break
        else:
            raise ValueError(S)
    require(total == comb(len(tops), t), total)
    print("excluded", total, "sets for", target, flush=True)


if __name__ == "__main__":
    test_earlier()
    direct(7, [(5,2,0), (4,1,2), (2,5,0), (2,2,3), (1,4,2)],
           [(5,1,1), (3,3,1), (3,1,3), (1,5,1), (1,3,3)],
           (1,3,6,10,14,18,14,5), 6)
    direct(9, [(6,3,0), (4,1,4), (2,5,2), (0,3,6)],
           [(9,0,0), (5,2,2), (2,5,2), (2,2,5)],
           (1,3,6,10,15,21,23,18,10,4), 7)
