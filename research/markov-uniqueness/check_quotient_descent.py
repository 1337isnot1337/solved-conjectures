"""Exact, bounded cross-checks for the Markoff quotient descent. No proof by search."""

from math import gcd


def quotient(a, b):
    q, r = divmod(a, b)
    assert not r
    return q


def powers(n):
    """Return a, b with (1+sqrt(2))**n = a + b*sqrt(2)."""
    a, b = 1, 0
    for _ in range(n):
        a, b = a + 2 * b, a + b
    return a, b


def update(indices, i):
    p, q, r = indices
    return ((2*q*r-p, q, r), (p, 2*p*r-q, r), (p, q, 4*p*q-r))[i]


def words(limit):
    """All nonrepeating walks starting at Z and ending at a proposed Y stop."""
    def visit(path, state, current, length, edges):
        # The opposite edges are YZ, XZ and XY, in this order.
        p, q, r = state
        a, b, c = edges
        assert powers(a)[1] == p and a % 2
        assert powers(b)[1] == q and b % 2
        assert powers(c)[0] == r and c % 2 == 0
        if current == 1:
            yield length, path
        nxt = update(state, current)
        assert update(nxt, current) == state
        changed = list(edges)
        changed[current] = sum(edges) - edges[current]
        for j in range(3):
            if j != current:
                cost = edges[3-current-j]
                assert cost > 0
                if length + cost <= limit:
                    yield from visit(path + [(current, nxt)], nxt, j,
                                     length + cost, tuple(changed))

    yield from visit([], (1, 1, 1), 2, 0, (1, 1, 0))


def division(v, indices, i):
    x, y, z = v
    p, q, r = indices
    if i == 0:
        return quotient(z**(4*q)-y**(2*r), x)
    if i == 1:
        return quotient(z**(4*p)-x**(2*r), y)
    return quotient(x**(2*q)+y**(2*p), z)


def reverse(path, t):
    """Check the actual divisions independently of the two-coordinate rule."""
    v = [1, t, 1]
    a, b = 1, 0
    for i, indices in reversed(path):
        old = v[i]
        v[i] = abs(division(v, indices, i))
        assert v[i] > 0
        if i == 1:
            a, b = b, a
        elif i == 2 and indices[0] == 1:
            b = 4*a-b
        else:
            b = -b
        prev = update(indices, i)
        assert abs(division(v, prev, i)) == old
        x, y, z = v
        assert gcd(x, y) == gcd(y, z) == gcd(z, x) == 1
        assert z % (t*t) == 1 and x*x % (t*t) == 1
        B = division(v, prev, 1)
        assert gcd(y, B) == t
        assert any((y-s*a*t) % t**3 == (B-s*b*t) % t**3 == 0
                   for s in (-1, 1))
    x, y, z = v
    Q = quotient(z**4-x*x-y*y, x*y)
    assert Q > 0 and Q % z == 0 and gcd(y, Q) == t
    d = abs(a-b)
    assert d % 2 and d <= 5**len(path)
    assert any((Q-s*t*d) % t**3 == 0 for s in (-1, 1))
    return v, Q


def main():
    assert powers(6)[1] == 70
    assert powers(5)[0] == 41
    assert sum(powers(i)[0] for i in (1, 3, 5)) == 49
    assert 4*70-41 == 239 and 70*41 > 12*239
    assert 2*29**2 > 41**2
    short = set()
    tested = 0
    for length, path in words(9):
        word = ''.join('XYZ'[i] for i, _ in path) + 'Y'
        assert length % 2 and len(path) <= length
        if length < 5:
            short.add(word)
        for t in (3, 6, 15, 30, 39, 78):
            (x, y, z), Q = reverse(path, t)
            if word in ('ZY', 'ZXY'):
                assert Q % 9 == 0
            elif word == 'ZYZY':
                u = t*t+1
                if t % 2:
                    d = quotient(z*z+y+1, u*u+1)
                    assert d > 0 and (Q-2) % d == 0 and d % 4 == 3
                else:
                    assert quotient(Q, t) % 4 == 3
            tested += 1
    assert short == {'ZY', 'ZXY', 'ZYZY'}
    print(f"Checked the height constants, short words and {tested} reverse examples.")


if __name__ == '__main__':
    main()
