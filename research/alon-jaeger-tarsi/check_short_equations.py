"""Exact checks for short-equations.md. Run with Python 3 and no options."""
from fractions import Fraction
from itertools import product

H = Fraction(57, 25)


def check_constants():
    # Power clears the denominators in the logarithmic forms of both bounds.
    for q, b in [(5, 996), (7, 818), (11, 646), (13, 598),
                 (17, 493), (19, 449), (23, 383), (29, 314), (31, 297)]:
        r = q - 1
        e = 1000 * (q - 2)
        if q <= 13:
            lhs = Fraction(4**e, q**(b * (q - 2)))
        else:
            lhs = (1 + H * H / r)**e / H**(b * (q - 2))
        u = 900 if q == 5 else 1000
        rhs = Fraction(q**(q - 2), r**(q - 1))**u
        assert lhs < rhs, q
    print("Exact cutoff inequalities:", 9)


def check_order_two():
    # Translating the variables reduces every forbidden vector to (0, b).
    q, r = 5, 4
    vectors = list(product(range(q), repeat=2))
    nz = list(product(range(1, q), repeat=2))
    rays = [(1, t) for t in range(q)] + [(0, 1)]
    dots = {b: [(b[0]*i + b[1]*j) % q for i, j in rays] for b in vectors}
    # Each proper subspace of a plane is either zero or a projective point.
    spaces = [()] + [(i,) for i in range(len(rays))]
    sets = range(16)
    matrices = pairs = comparisons = 0
    for a, b, c, e in product(range(q), repeat=4):
        if (a*e - b*c) % q == 0:
            continue
        matrices += 1
        hist = dict.fromkeys(vectors, 0)
        for i, j in nz:
            for k, l in nz:
                hist[(k-a*i-b*j) % q, (l-c*i-e*j) % q] += 1
        masks = []
        for i, j in rays:
            word = ((a*i+c*j) % q, (b*i+e*j) % q, i, j)
            masks.append(sum(1 << t for t, z in enumerate(word) if z))
        weights = [mask.bit_count() for mask in masks]
        # All counts below use the common denominator r**4.
        signed = [(-1)**w * r**(4-w) for w in weights]
        full = {}
        for v in vectors:
            h = hist[(-v[0]) % q, (-v[1]) % q]
            full[v] = h * q*q
            assert full[v] == r**4 + sum(
                x * (r if t == 0 else -1) for x, t in zip(signed, dots[v]))
        for sub in spaces:
            u = len(sub)
            missing = [i for i in range(len(rays)) if i not in sub]
            d = min(weights[i] for i in missing)
            mass = r * sum(abs(signed[i]) for i in missing)
            exp_mass = 0
            for s in sets:
                num = r * sum(masks[i] & s == masks[i] for i in missing)
                if num:
                    assert s.bit_count() >= d
                    assert num <= q**(s.bit_count()-d+1)
                exp_mass += (r-1)**(4-s.bit_count()) * num
            assert exp_mass == mass
            assert mass * q**(d-1) <= r**4 * 4**2
            assert mass * H**d <= r**4 * (1 + H*H/r)**2
            pairs += 1
            for v in vectors:
                if u == 0:
                    relaxed = r**4
                else:
                    j = sub[0]
                    relaxed = q * sum(n for w, n in hist.items()
                                      if (dots[w][j] + dots[v][j]) % q == 0)
                    assert relaxed == r**4 + signed[j] * (
                        r if dots[v][j] == 0 else -1)
                assert abs(full[v] - relaxed) <= mass
                if relaxed:
                    assert relaxed**(q-2) * r**(u*(q-1)) >= (
                        r**4 * q**u)**(q-2)
                comparisons += 1
    assert (matrices, pairs, comparisons) == (480, 3360, 84000)
    print("Matrices, subspace tests, forbidden-vector comparisons:",
          matrices, pairs, comparisons)


if __name__ == "__main__":
    check_constants()
    check_order_two()
