"""Check the deficit, incidence and shift estimates on Flammenkamp's mpn.gz."""

import argparse
import gzip
from collections import Counter
from contextlib import nullcontext
from fractions import Fraction
from math import gcd, prod


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def outside(n, primes):
    for p in primes:
        n //= p ** valuation(n, p)
    return n


def check_splits(bases, powers, sigmas, k):
    for selected, extra in [
        (bases[:3], bases[-2:]),
        (bases[1::3], bases[::7]),
        (bases[-3:], bases[:4]),
    ]:
        others = set(bases) - set(selected)
        protected = set(selected) | set(extra)
        v = prod(powers[p] for p in others)
        h = v // gcd(v, prod(sigmas[p] for p in selected))
        rest = outside(prod(sigmas[p] for p in others), protected)
        assert k * outside(h, protected) % rest == 0


def check(archive, graph_file):
    stats = Counter()
    minima = {}
    factor_cache = {}
    for row in archive:
        fields = row.split("|")
        k = ord(fields[0]) - ord("a") + 1
        if k < 3:
            continue
        exponents = {}
        for token in fields[6].split("."):
            p, marker, a = token.partition("^")
            exponents[int(p)] = int(a) if marker else 1
        bases = sorted(exponents)
        powers = {p: p**a for p, a in exponents.items()}
        sigmas = {p: (value * p - 1) // (p - 1) for p, value in powers.items()}
        n = prod(powers.values())
        assert prod(sigmas.values()) == k * n
        k_factors = {d: valuation(k, d) for d in range(2, k+1)
                     if k % d == 0 and all(d % h for h in range(2, d))}
        targets = set(bases) | set(k_factors)
        total_exponents = sum(exponents.values())
        count = len(bases)
        excess = 0
        edges = set()
        for q, a in exponents.items():
            key = (q, a)
            if key not in factor_cache:
                factors = {p: valuation(sigmas[q], p) for p in targets if sigmas[q] % p == 0}
                assert prod(p**b for p, b in factors.items()) == sigmas[q]
                factor_cache[key] = factors
            factors = factor_cache[key]
            excess += len(factors) - 1
            edges.update(tuple(sorted((p, q))) for p in factors if p in exponents)
            covered = sum(min(b, exponents.get(p, 0)) for p, b in factors.items())
            full = sum(p in exponents and b >= exponents[p] for p, b in factors.items())
            missing = total_exponents - a - covered
            distinct = count - 1 - full
            power = count - 2 - missing - distinct - sum(k_factors.values())
            assert 2**max(0, power) <= count + len(k_factors) + 2
            stats["rows"] += 1
            stats["fully supplied"] += missing == 0
            if q == 2:
                continue
            v = n // powers[q]
            g = gcd(v, q+1)
            mersenne = q+1 == 2**(exponents.get(2, 0)+1)
            if a == 1 and not mersenne:
                assert 2 * (v // g) > q
            qpart = q**(a+k_factors.get(q, 0))
            leftover = (k*n // sigmas[q]) // qpart
            if a % 2 == 0:
                assert leftover % g == 0
            if a % 2 and mersenne:
                stats["Mersenne exceptions"] += 1
                continue
            odd_shared = [p for p in exponents if p != 2 and g % p == 0]
            assert 6*prod(odd_shared)*leftover >= g*prod(p-1 for p in odd_shared)
            category = "one" if a == 1 else "larger odd" if a % 2 else "even"
            stats[category] += 1
            ratio = Fraction(v, qpart*g)
            if category not in minima or ratio < minima[category][0]:
                minima[category] = ratio, q, a, k
        assert count <= 2*excess - 2*(len(targets)-count) + len(k_factors) + 4
        check_splits(bases, powers, sigmas, k)
        stats["splits"] += 3
        stats["integers"] += 1
        if graph_file is not None:
            indices = {p: i for i, p in enumerate(bases)}
            print(k, count, len(edges), file=graph_file)
            for p, q in sorted(edges):
                print(indices[p], indices[q], file=graph_file)
    for name, value in sorted(stats.items()):
        print(name, value)
    for name, (ratio, q, a, k) in sorted(minima.items()):
        print(name, "minimum", ratio, "at q, a, k =", q, a, k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive")
    parser.add_argument("--graphs", help="optional output path for the matching checker")
    args = parser.parse_args()
    graphs = open(args.graphs, "w") if args.graphs else nullcontext()
    with gzip.open(args.archive, "rt", encoding="latin-1") as rows, graphs as output:
        check(rows, output)
