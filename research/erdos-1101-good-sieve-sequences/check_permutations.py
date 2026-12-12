"""Small exact checks for PERMUTATIONS.md. Run with assertions enabled."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, gcd, prod


def survivor_offsets(F, m):
    out = []
    j = 0
    while len(out) < m:
        j += 1
        if gcd(j, F) == 1:
            out.append(j)
    return out


def crt(primes, F, offsets):
    P = prod(primes)
    return (-sum(b * (P//p) * pow(F*(P//p), -1, p)
                 for p, b in zip(primes, offsets))) % P


def covers(counts):
    primes = (11, 13, 17, 19, 23)
    P = prod(primes)
    for size in range(2, len(primes)+1):
        for sub in combinations(primes, size):
            M = prod(sub)
            removed = P//M
            for F in (1, 2, 6):
                offsets = survivor_offsets(F, size)
                sites = set()
                for assignment in permutations(offsets):
                    z = crt(sub, F, assignment)
                    assert all((F*z + j) % p == 0 for p, j in zip(sub, assignment))
                    assert all(gcd(F*z + j, F*M) > 1
                               for j in range(1, offsets[-1]+1))
                    for h in (1, 2, 7, 11):
                        phase = -sum(j * (M//p) * h * removed
                                     * pow(F*(P//p), -1, p)
                                     for p, j in zip(sub, assignment))
                        assert phase % M == h*z % M
                        counts["deletion and frequency identities"] += 1
                    sites.add(z)
                    counts["permuted covers"] += 1
                # Each p exceeds the difference of the extreme offsets.
                assert len(sites) == factorial(size)
                assert min(sites) > 0
                if F == 6 and size == 5:
                    counts["example modulus"] = M
                    counts["example first z"] = min(sites)


def short_intervals(counts):
    for p in (7, 11, 13, 17, 23, 31, 53, 83):
        for L in range(1, p):
            if 2*L*L >= p:
                break
            for start in range(p):
                points = [x for x in range(start, start+L) if x % p]
                ratios = {}
                for a, b in product(points, repeat=2):
                    ratios.setdefault(a*pow(b, -1, p) % p, []).append((a, b))
                energy = sum(len(group)**2 for group in ratios.values())
                mult = Counter(a*b % p for a, b in product(points, repeat=2))
                assert energy == sum(x*x for x in mult.values())
                for group in ratios.values():
                    if len(group) < 2:
                        continue
                    a, b = group[0]
                    x, y = group[1]
                    dx, dy = x-a, y-b
                    assert all(dx*(v-b) == dy*(u-a) for u, v in group)
                    d = max(abs(dx), abs(dy)) // gcd(dx, dy)
                    assert d*(len(group)-1) <= L-1
                    counts["nonsingleton lines"] += 1
                counts["intervals"] += 1


def products(pool, length):
    return Counter(prod(xs) for xs in product(pool, repeat=length))


def character_identity(counts):
    # Sum over characters by orthogonality, without floating point roots.
    pool = (3, 5, 7, 11, 13, 17)
    for length in (2, 4):
        a = products(pool, length)
        norm = sum(v*v for v in a.values())
        assert norm <= factorial(length)*len(pool)**length
        assert sum(a.values()) == len(pool)**length
        maxq, total, sampled = 0, 0, 0
        for d in (1, 2, 3):
            for core in combinations(pool, d):
                R = prod(core)
                phi = prod(p-1 for p in core)
                maxq = max(maxq, R)
                by_residue = Counter()
                for v, k in a.items():
                    by_residue[v % R] += k
                starred, reduced = 0, 0
                for x, bx in by_residue.items():
                    for y, by in by_residue.items():
                        # The Ramanujan sum at x-y for squarefree R.
                        kernel = prod(p-1 if (x-y) % p == 0 else -1 for p in core)
                        term = bx*by*kernel
                        reduced += term
                        if gcd(x*y, R) == 1:
                            # Among the p-1 characters, exclude the principal.
                            starred += bx*by*prod(p-2 if (x-y) % p == 0 else -1
                                                   for p in core)
                assert 0 <= R*starred <= phi*reduced
                total += starred
                sampled += reduced
                counts["starred character sums"] += 1
        assert total <= sampled <= (maxq**2 + 13*max(a))*norm


def centered_expansion(counts):
    pool = (5, 7, 11, 13)
    a = products(pool, 3)
    for core in combinations(pool, 2):
        W = prod(core)
        for k, q in ((1, 2), (2, 3), (3, 1)):
            targets = {p: {x for x in range(1, p)
                           if (k*pow(q*(W//p)*x, -1, p) % p)*3 < p}
                       for p in core}
            scale = prod(p-1 for p in core)
            direct = expanded = 0
            for v, weight in a.items():
                if all(v % p in targets[p] for p in core):
                    direct += weight*scale
                terms = []
                for p in core:
                    mu = len(targets[p])
                    g = (p-1)*(v % p in targets[p])-mu if v % p else 0
                    terms.append((mu, g))
                value = sum(prod(row) for row in product(*terms))
                assert value >= 0
                if gcd(v, W) == 1:
                    assert value == scale*all(v % p in targets[p] for p in core)
                expanded += value*weight
            assert expanded >= direct
            counts["centered expansions"] += 1


def main():
    counts = Counter()
    covers(counts)
    short_intervals(counts)
    character_identity(counts)
    centered_expansion(counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
