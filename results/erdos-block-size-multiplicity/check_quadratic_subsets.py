"""Finite checks for the proof on dense subsets. Only the standard library."""

from collections import Counter
from itertools import combinations, product
from math import comb


def difference_laws(q):
    points = list(product(range(q), repeat=2))
    for h in range(1, q):
        phi = [(t * pow(h, -1, q) % q, t * t * pow(2 * h, -1, q) % q)
               for t in range(q)]
        dist = Counter(((r - s) % q, (a - b) % q)
                       for r, a in phi for s, b in phi)
        assert all(dist[x, z] == (1 if x else q if z == 0 else 0)
                   for x, z in points)


def slopes(q):
    """Every unordered pair of coefficients, base row and two distinct slopes.

    Translation by the base ordinate commutes with both sides of the identity.
    """
    checked = 0
    for a, c in combinations(range(q), 2):
        h, m = (c - a) % q, (c + a) * pow(2, -1, q) % q
        inv_h, inv_2h = pow(h, -1, q), pow(2*h, -1, q)
        for x in range(q):
            pairs = set()
            for y in range(q):
                if y == x:
                    continue
                d, inv_d = (y - x) % q, pow(y - x, -1, q)
                for z in range(q):
                    r = (z * inv_d - a * d) % q
                    s = (z * inv_d - c * d) % q
                    assert r != s and (r, s) not in pairs
                    pairs.add((r, s))
                    t, u = r - 2 * m * x, s - 2 * m * x
                    assert (x + (t-u)*inv_h) % q == y
                    Z = (-m*x*x + (t*t-u*u)*inv_2h) % q
                    assert Z == (z - m*y*y) % q
                    checked += 1
            assert len(pairs) == q * (q-1)
    assert checked == comb(q, 2) * q*q * (q-1)
    return checked


def phases(q):
    """Compare actual phase coefficients with the exceptional row formula."""
    checked = 0
    for a in range(q):
        for b, c in combinations([z for z in range(q) if z != a], 2):
            # Fix one value of A. Change the two normalized linear terms.
            for A in range(1, q):
                for delta in range(q):
                    found = set()
                    for x in range(q):
                        linear1 = (delta - 2*(a+b)*A*x) % q
                        linear2 = (-2*(a+c)*A*x) % q
                        if linear1 == linear2:
                            found.add(x)
                    assert found == {delta * pow(2*(b-c)*A, -1, q) % q}
                    checked += 1
    return checked


def count_errors(q):
    """Test the ordered missing-endpoint count with split curves on sparse rows."""
    P = {(x, b) for x, b in product(range(q), repeat=2)
         if (b+x*x+x*b) % q < (q+1)//2}
    lines = {(t, z): {(x, b) for x, b in P if b == (t*x+z) % q}
             for t, z in product(range(q), repeat=2)}
    chosen = {label: set(points) if len(points) >= 2 else set()
              for label, points in lines.items()}
    for (t, z), block in chosen.items():
        if t == 0 and len(block) >= 4:
            block.remove(min(block))
    exposure = sum(len(B)*(len(lines[L])-len(B)) for L, B in chosen.items())
    via_pairs = 0
    for (x, b), (y, z) in product(P, repeat=2):
        if x == y:
            continue
        t = (z-b)*pow(y-x, -1, q) % q
        block = chosen[t, (b-t*x) % q]
        via_pairs += (x, b) in block and (y, z) not in block
    assert via_pairs == exposure
    assert sum((q*len(L)-len(P))**2 for L in lines.values()) <= q**3*len(P)
    return len(P), exposure


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for prime in (3, 5, 7, 11, 13, 17, 19):
        difference_laws(prime)
        print(prime, slopes(prime), phases(prime), *count_errors(prime), flush=True)
