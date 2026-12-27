"""Check the two examples and exclude the degree-44 midpoint directly.

Only divisibility, support and cardinality are used. No path decomposition.
Python 3.10 or later. There are no third-party dependencies.
"""
from itertools import combinations, product
from math import comb


def require(test, data):
    if not test:
        raise ValueError(data)


def endpoints(r):
    d = 6*r + 2
    for s in (0, 1):
        yield ([(1, a, d-1-a) for a in (2*r-2, 4*r+1, 5*r+1-s)]
               + [(0, a, d-a) for a in (r-2+s, 3*r-1+s)])


def row(top):
    # Encode monomials x^i y^j z^k within each degree by distinct bit positions.
    d = sum(top)
    bits = [0]*(d+1)
    for i, j, k in product(*(range(a+1) for a in top)):
        bits[i+j+k] |= 1 << (i*(d+1)+j)
    return bits


def union(rows, j):
    value = 0
    for r in rows:
        value |= r[j]
    return value


def midpoint(r):
    d, pos = 6*r + 2, 5*r + 2
    counts = []
    for tops in endpoints(r):
        require(len(set(tops)) == 5 and all(sum(t) == d for t in tops), tops)
        rows = list(map(row, tops))
        counts.append([union(rows, j).bit_count() for j in range(d+1)])
    high, low = counts
    require(high[:3] == [1, 3, 5], high)
    require((high[pos], low[pos]) == (8*r+2, 8*r), counts)
    require([j for j in range(d+1) if high[j] != low[j]] == [pos], counts)
    low[pos] += 1
    return low


def exclude(h):
    d, t = len(h)-1, h[-1]
    require(h[:3] == [1, 3, 5], h)

    # A missing mixed quadratic permits at most two distinct immediate
    # divisors per top, since no top then uses all three variables.
    require(h[-2] > 2*t, h)

    # A missing square may be relabelled x^2. List all possible tops.
    xrow = [row((1, a, d-1-a)) for a in range(d)]
    binary = [row((0, a, d-a)) for a in range(d+1)]
    total = 0
    j = max(i for i, value in enumerate(h) if value == 2*i+1)
    for b in range(t+1):
        q = t-b
        total += comb(d, b)*comb(d+1, q)
        if 3*b+2*q < h[-2]:
            continue
        # For this b, every candidate consists of b members of xrow and
        # q binary members. No binary monomial adds a divisor containing x.
        for selected in combinations(xrow, b):
            # At any full degree j all j monomials containing x are needed.
            if (union(selected, j) >> (d+1)).bit_count() != j:
                continue
            covered = {}
            for i in range(d-1, 0, -1):
                mask = union(selected, i)
                missing = h[i] - mask.bit_count()
                # One binary top can supply at most d-i+1 more monomials.
                if missing < 0 or missing > q*(d-i+1):
                    break
                covered[i] = mask
            else:
                for extra in combinations(binary, q):
                    for i, old in covered.items():
                        if (old | union(extra, i)).bit_count() != h[i]:
                            break
                    else:
                        raise ValueError("found an intermediate realization")
    require(total == comb(2*d+1, t), total)
    return total


if __name__ == "__main__":
    for r in range(7, 31):
        midpoint(r)
    target = midpoint(7)
    print("Checked the two endpoints for 7 through 30.")
    print("Degree-44 midpoint:", target)
    print("Excluded by the missing-square check:", exclude(target))
