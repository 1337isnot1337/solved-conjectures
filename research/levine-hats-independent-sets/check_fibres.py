"""Exercise the conditional two-row calculation in fibres.md with rational arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("failed conditional matrix check")


def side(rows, labels, output, r, s, bounded):
    """Split one observer's response, on a row whose first L hats are white."""
    size, n = len(rows), len(rows[0])
    masses = Counter(labels)
    out = [output[z] for z in labels]
    counts = Counter(out)
    probs = [F(counts[b], size) for b in range(n)]
    d = max(Counter(output[z] for z in masses).values())
    cutoff = 2**(r+s) if not bounded else d*2**s
    parts = [[[F(0) for _ in range(n)] for _ in range(n)] for _ in range(3)]
    amount = [0, 0, 0]
    small = Counter()
    free = [a for a in range(n) if any(x[a] == 1 for x in rows)]
    for x, z, b in zip(rows, labels, out):
        if masses[z]*cutoff >= size:
            k = 0
        elif not bounded and masses[z]*2**r < counts[b]:
            k = 1
        else:
            k = 2
            small[b] += 1
        amount[k] += 1
        for a in free:
            parts[k][a][b] += F(x[a], size)
    require(all(c*2**s <= size for c in small.values()))
    if bounded:
        require(amount[1] == 0)
    # Round log(2) upwards to 1 in the small-event bound.
    require(sum(x*x for row in parts[2] for x in row) <= F(2*s, 2**s))
    bias = [F(0)]*n
    for a in free:
        for z, count in masses.items():
            if count*cutoff >= size:
                total = sum(x[a] for x, label in zip(rows, labels) if label == z)
                bias[a] += F(total*total, count*size)
        require(sum(parts[0][a][b]**2 / p for b, p in enumerate(probs) if p)
                <= bias[a] <= 1)
    return parts, probs, bias, out, F(amount[1], size), amount


def test_pair(n, length, r, s, bounded, rng):
    rows = [(-1,)*length + x for x in product((-1, 1), repeat=n-length)]
    # Evaluate two independent rows for a fixed external context.
    def draw():
        labels = [rng.randrange(rng.choice((2, 4, 2**n))) for _ in rows]
        outputs = {z: rng.randrange(n) for z in sorted(set(labels))}
        return side(rows, labels, outputs, r, s, bounded)

    m, sb, bi, j, em, cm = draw()
    v, ra, bj, i, ev, cv = draw()
    direct = F(sum(x[a]*y[b] for x, b in zip(rows, j) for y, a in zip(rows, i)
                   if a >= length and b >= length), len(rows)**2)
    terms = {}
    for k, ell in product(range(3), repeat=2):
        terms[k, ell] = sum(m[k][a][b]*v[ell][b][a]
                            for a, b in product(range(length, n), repeat=2))
    require(sum(terms.values()) == direct)
    require(abs(sum(x for key, x in terms.items() if 1 in key)) <= em+ev)
    require((terms[2, 0]+terms[2, 2])**2 <= F(2*s, 2**s))
    require(terms[0, 2]**2 <= F(2*s, 2**s))
    require(2*terms[0, 0] <= sum(p*x for p, x in zip(ra, bi))
            + sum(p*x for p, x in zip(sb, bj)))
    return [a+b for a, b in zip(cm, cv)]


def main():
    rng = Random(1452)
    for bounded in (False, True):
        tests, sizes = 0, [0]*3
        for n in range(2, 7):
            for length, r, s in product(range(n+1), (0, 1, 2), (2, 3)):
                sample = test_pair(n, length, r, s, bounded, rng)
                sizes = [a+b for a, b in zip(sizes, sample)]
                tests += 1
        require(sizes[0] and sizes[2] and (bounded or sizes[1]))
        print("bounded" if bounded else "general", tests, "slices, row counts", sizes)


if __name__ == "__main__":
    main()
