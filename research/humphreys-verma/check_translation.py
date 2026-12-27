"""Finish type B3 at p=3. Run with assertions enabled, next to check_b3.py."""
import check_b3 as c


def quotient_characters():
    """Solve the triangular system again, retaining its projective quotients."""
    c.den = c.orbit(c.rho)
    c.simples = {w: c.restricted(w) for w in c.allowed}
    result = {}
    for i in sorted(c.allowed, key=c.height, reverse=True):
        y = c.simple(c.minus(c.delta, i)).copy()
        numerator = c.mul(c.den, y)
        for j in c.allowed:
            h = c.projected_product(numerator, c.simple(j))
            if i == j:
                assert h == {c.zero: 1}
            elif h:
                assert j in result
                c.incr(y, c.mul(c.twist(h), result[j]), -1)
        result[i] = y
    return result


def check():
    vector, surplus = (1, 0, 0), (2, 0, 2)
    quot = quotient_characters()
    orbit = {c.vac(x) for x in c.orbit(c.rho)}
    block = [j for j in c.allowed if c.vac(c.plus(j, c.rho)) in orbit]
    print("Linkage list", [c.name(j) for j in block])

    # Socle multiplicities, both by Steinberg projection and by adjunction.
    num = c.mul(c.den, c.mul(quot[vector], c.simple(vector)))
    socle = {}
    for j in block:
        h = c.projected_product(num, c.simple(j))
        factors = c.comp(c.mul(c.simple(vector), c.simple(j)))
        assert all(n > 0 for n in factors.values())
        other = {}
        for w, n in factors.items():
            if c.vac(w) == vector:
                c.incr(other, c.simple(c.rescale(w)), n)
        assert h == other
        if h:
            socle[j] = h
    assert socle == {c.zero: {c.zero: 1}, surplus: {c.zero: 1}}
    print("Socle", {c.name(j): h for j, h in socle.items()})

    # Hom_N(P_202, P_000 + P_202), divided by the Frobenius twist.
    y = quot[c.zero].copy()
    c.incr(y, quot[surplus])
    product = c.mul(quot[surplus], y)
    contracted = {c.rescale(w): n for w, n in product.items() if c.vac(w) == c.zero}
    factors = c.comp(contracted)
    assert factors and all(n > 0 for n in factors.values())
    print("Hom", {c.name(w): n for w, n in sorted(factors.items())})
    for w in factors:
        if w != c.zero:
            costandard = c.comp(c.ordinary(w))
            assert all(n > 0 for n in costandard.values())
            assert c.zero not in costandard
    print("No possible first-cohomology factor")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
