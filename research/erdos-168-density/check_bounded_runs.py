"""Exact finite checks for the bounded-run criterion in Erdős 168(ii)."""

from fractions import Fraction

from check import before, labels


def swap(w, i, j):
    a = labels(i, j)
    b = ((i - j) % 3,)

    def value(add):
        return min(w[k] + add.count(k) for k in range(3))

    return value(a + b) - value(a) - value(b) + value(())


def table(eta):
    entries = {}
    rest = Fraction(1)
    for i in range(11):
        for j in range(1, 7):
            d = 2**i * 3**j
            if d > 1024:
                continue
            rest -= Fraction(1, d)
            w = before(i, j, 0)
            w[(i - j) % 3] -= eta
            entries[i, j] = swap(w, i, j)
    total = sum(Fraction(v, 2**i * 3**j) for (i, j), v in entries.items())
    assert total == (Fraction(187, 1458), Fraction(-2015, 31104))[eta]
    assert rest < Fraction(1, 100) and abs(total) - rest > Fraction(1, 20)
    print("eta", eta, "signed sum", total, "tail", rest)
    return entries


def convergents(digits):
    a, b, c, d = 0, 1, 1, 0
    result = []
    for t in digits:
        a, b, c, d = b, a + t*b, d, c + t*d
        result.append((b, d))
    return result


def direct_jump(i, j, n, d):
    """Count the original labels row by row, without using a return identity."""
    counts = [1, 0, 0]
    for y in range(1, j + i*d//n + 1):
        length = i - n*(y-j)//d
        assert length >= 0
        # Each full triple contributes equally to every colour in its row.
        for x in range(length % 3):
            for colour in labels(x, y):
                counts[colour] += 1
    old = min(counts)
    for colour in labels(i, j):
        counts[colour] += 1
    return min(counts) - old


def difference(a, b):
    return a[0] - b[0], a[1] - b[1]


def check_returns(prefix, tables):
    # The final rational is used only up to indices below its denominator.
    conv = convergents(prefix + [1, 3] * 8)
    n, d = conv[-1]
    assert 19*d < 12*n and 5*n < 8*d
    returns = conv[len(prefix)+1:len(prefix)+8:2]
    assert len(returns) == 4
    errors = [n*v-d*u for u, v in returns]
    assert all(e*errors[0] > 0 for e in errors)
    assert len({v % 3 for u, v in returns}) == 1
    assert all((u+v) % 3 == 0 for u, v in returns)
    a, b, c, z = returns
    first = difference(z, c)
    second = difference(first, difference(b, a))
    minus, plus = sorted([first, second], key=lambda w: n*w[1] - d*w[0])
    assert n*minus[1] < d*minus[0] and n*plus[1] > d*plus[0]
    assert all(u % 3 == v % 3 == 0 for u, v in (minus, plus))
    assert max(z[1], plus[1], minus[1]) + 20 < d

    # Store S(k) in the basis 1, omega.
    sums = [(0, 0)]
    for k in range(1, z[1] + 1):
        dx, dy = [(1, 0), (0, 1), (-1, -1)][(-k - n*k//d) % 3]
        x, y = sums[-1]
        sums.append((x+dx, y+dy))
    for u, v in returns:
        assert sums[v-1] == ((0, 0) if v % 3 == 1 else (-1, -1))
    eta = int(errors[0] > 0)
    assert sums[minus[1]-1] == sums[plus[1]-1] == [(-1, 0), (0, -1)][eta]

    # Form the actual word in blocks between 8/5 and 19/12.
    x = y = 0
    states = []
    cuts = {}
    while y < max(plus[1], minus[1]):
        p, q = (8, 5) if n*y-d*x >= 8*d-5*n else (19, 12)
        for k in range(1, q+1):
            assert x + p*k//q == n*(y+k)//d
        cuts[x, y] = len(states)
        states.append((x % 3, y % 3, sums[y], p))
        x += p
        y += q
    left, right = (cuts[u-8, v-5] for u, v in (minus, plus))
    assert states[left-3:left] == states[right-3:right]
    assert states[left][3] != states[right][3]

    for i, j in list(tables[eta]) + [(i, 1) for i in range(-7, 0)]:
        delta = direct_jump(minus[0]+i, j, n, d) - direct_jump(plus[0]+i, j, n, d)
        assert delta == tables[eta].get((i, j), 0), (i, j, delta)
    print("returns", returns, "cuts", left, right, "direct jumps agree")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    results = [table(0), table(1)]
    check_returns([1, 1, 1, 2, 2, 2], results)
    check_returns([1, 1, 1, 2, 2, 3, 2], results)
