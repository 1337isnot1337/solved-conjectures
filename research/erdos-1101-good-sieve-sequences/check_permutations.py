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


def moment_at_fixed_modulus(counts):
    # Compute both moments exactly by character orthogonality.
    pool = (3, 5, 7, 11, 13, 17)
    L = len(pool)
    for length in (1, 2, 3):
        first = products(pool, length)
        second = products(pool, 2*length)
        assert sum(first.values()) == L**length
        assert max(first.values()) <= factorial(length)
        for core in combinations(pool, length):
            R = prod(core)
            phi = prod(p-1 for p in core)
            moments = []
            for distribution in (first, second):
                by_residue = Counter()
                for n, weight in distribution.items():
                    if gcd(n, R) == 1:
                        by_residue[n % R] += weight
                moments.append(phi*sum(weight**2 for weight in by_residue.values()))
                if distribution is first:
                    assert sum(by_residue.values()) == (L-length)**length
                    assert max(by_residue.values()) <= (
                        1 + max(first)//R)*factorial(length)
            lo, hi = moments
            assert hi <= lo*L**(2*length)
            assert lo <= (R+max(first))*factorial(length)*L**length
            counts["fixed-modulus moment pairs"] += 1


def phase_expansion(counts):
    # At f=1,2, check the fourth power of (7) without complex arithmetic.
    # The fourth power sum of the coefficients is the energy / phi^3.
    # In particular, the test retains principal characters.
    pool = (5, 7, 11, 13, 17)
    for f in (1, 2):
        a = products(pool, 3*f)
        moment_products = products(pool, 2*f)
        for core in combinations(pool, f):
            R = prod(core)
            phi = prod(p-1 for p in core)
            by_residue = Counter()
            for v, weight in moment_products.items():
                if gcd(v, R) == 1:
                    by_residue[v % R] += weight
            moment = phi*sum(z*z for z in by_residue.values())
            for k, q in ((1, 2), (2, 3), (3, 1)):
                targets = {p: {x for x in range(1, p)
                               if (k*pow(q*(R//p)*x, -1, p) % p)*3 < p}
                           for p in core}
                direct = sum(w for n, w in a.items()
                             if all(n % p in targets[p] for p in core))
                energy = 1
                for p in core:
                    mult = Counter(x*y % p for x, y in product(targets[p], repeat=2))
                    energy *= sum(z*z for z in mult.values())
                assert direct**4 * phi**3 <= energy * moment**3
                counts["joint phase fourth powers"] += 1


def main():
    counts = Counter()
    covers(counts)
    short_intervals(counts)
    moment_at_fixed_modulus(counts)
    phase_expansion(counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
