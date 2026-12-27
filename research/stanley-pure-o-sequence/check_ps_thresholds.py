"""Verify the two-ball thresholds in the accompanying note. Python 3.10+."""

from collections import Counter
from itertools import product
from pathlib import Path


def require(condition, data):
    if not condition:
        raise ValueError(data)


def partitions(total, width, least=1):
    """All nondecreasing positive parts of a given length."""
    if width == 0:
        if total == 0:
            yield ()
    else:
        for i in range(least, total // width + 1):
            for rest in partitions(total - i, width - 1, i):
                yield (i,) + rest


def term(shift, lengths):
    """Coefficients of t^shift times the bracket product, including the shift."""
    result = [0] * shift + [1]
    for length in lengths:
        out = [0] * (len(result) + length - 1)
        for i, v in enumerate(result):
            for j in range(length):
                out[i+j] += v
        result = out
    return result


def fits(sizes, capacities):
    """The sizes are sorted. Test their smallest len(capacities) entries."""
    return all(x <= y for x, y in zip(sizes, sorted(capacities)))


def candidates(d, m):
    """Generate a superset of the profiles left after the two constructions."""
    n = d + m
    for a in range(1, d+1):
        for B in partitions(n-a, m-1):
            if B.count(1) > 1:
                continue
            s = term(0, (a,) + B)
            for C in product(*(range(1, b+1) for b in B)):
                q = sum(B) - sum(C)
                if q == 0:
                    continue
                e = term(a, (q,) + C)
                for p, (b, c) in enumerate(zip(B, C)):
                    if 1 in B and b != 1:
                        continue
                    # Either the second core is A union C_p with c < b,
                    # or the second core is B_p with b = c.
                    u = a+c if c < b else b
                    for D in partitions(n-u, m):
                        if c < b:
                            if not fits(D, C[:p] + (b-c,) + C[p+1:]):
                                continue
                        else:
                            if not fits(D, B[:p] + B[p+1:]):
                                continue
                            capacities = sorted(C[:p] + (q,) + C[p+1:])
                            if sum(max(0, x-y) for x, y in zip(D, capacities)) > a:
                                continue
                        f = term(u, D)
                        require(len(s) == len(e) == len(f) == d+1, (a, B, C, p, D))
                        yield tuple(x+y+z for x, y, z in zip(s, e, f))


def verify():
    needed = set()
    for d in range(1, 8):
        for m in range(2, d+3):
            if d > 5 and d+m > 9:
                continue
            for h in candidates(d, m):
                require((h[0], h[1], h[-1]) == (1, m, 3), (d, m, h))
                needed.add(h)
    counts = Counter(len(h)-1 for h in needed)
    print('Distinct candidate counts by degree', sorted(counts.items()))
    require(counts == {1: 1, 2: 3, 3: 10, 4: 34, 5: 122, 6: 49, 7: 6}, counts)

    # Read actual generators, independently enumerate every divisor and count by degree.
    witness_file = Path(__file__).with_name('ps-two-ball-witnesses.txt')
    for line in witness_file.read_text(encoding='ascii').splitlines():
        tops = [tuple(map(int, word)) for word in line.split()]
        require(len(tops) == len(set(tops)) == 3, line)
        d, m = sum(tops[0]), len(tops[0])
        require(all(len(top) == m and sum(top) == d for top in tops), line)
        divisors = set()
        for top in tops:
            divisors.update(product(*(range(i+1) for i in top)))
        counts = Counter(map(sum, divisors))
        h = tuple(counts[j] for j in range(d+1))
        require(h in needed and h[1] == m, (line, h))
        needed.remove(h)
    require(not needed, needed)
    print('All candidate profiles have explicit pure realizations.')


if __name__ == '__main__':
    verify()
