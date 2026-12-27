"""Check the examples in gap-excess.md with integer arithmetic."""

from itertools import accumulate, product


def data(gaps):
    """Input the ordered consecutive gaps of the most likely labels."""
    r = min(gaps)
    assert 0 < r and gaps[0] == r
    units = tuple(accumulate(gaps, initial=0))
    p = next((i for i, g in enumerate(gaps) if g != r), len(gaps))
    other = {y-x for i, x in enumerate(units) for y in units[i+2:]}
    return units, set(gaps), other, (p+1)*r


def forced(limit, excesses):
    """Submonoid below limit by reachability from zero."""
    w = {0}
    for x in range(limit):
        if x in w:
            w.update(x + e for e in excesses if x + e < limit)
    return w


def tests(gaps, excesses=None):
    """Return W and witnesses for the difference and translated-gap tests."""
    _, g, n, limit = data(gaps)
    if excesses is None:
        excesses = {x - min(g) for x in g if x > min(g)}
    w = forced(limit, excesses)
    diff = {x-y for x in w for y in w} & (g | n)
    clash = {x+y for x in w for y in g} & {x+y for x in w for y in n}
    return w, diff, clash


def compare(gaps, near):
    """Check selected older necessary conditions on the first die alone."""
    units, g, n, _ = data(gaps)
    r, span = min(g), units[-1]
    assert gaps == gaps[::-1] and len(g) > 1 and not g & n
    assert r < near < span-near < span-r
    assert span*r < 9*near**2
    # OL's forced positive positions cannot be differences of units.
    for t in (near, span - near):
        assert all(t+u not in g | n for u in g | {0})
        assert all(i*t not in g | n for i in range(1, 5))


def main():
    gaps = (5, 7, 7, 5)
    compare(gaps, 11)
    w, diff, clash = tests(gaps)
    assert not diff and not clash and 13-5 in w

    gaps = (10, 14, 13, 14, 10)
    compare(gaps, 29)
    for e in (3, 4):
        _, diff, clash = tests(gaps, {e})
        assert not diff and not clash
    assert 10 in tests(gaps)[1]

    for p in range(3, 41):
        r = 3*p+1
        gaps = (r,)*p + (r+p,)*2 + (r,)*p
        compare(gaps, p*r+1)
        assert p*r in tests(gaps)[1]

    for r in range(5, 101):
        gaps = (r, 2*r+1, 4*r+2, 2*r+1, r)
        compare(gaps, 5*r)
        w, diff, clash = tests(gaps)
        assert w == {0, r+1} and not diff and 4*r+2 in clash

    count = 0
    for limit in range(2, 21):
        for a in range(1, 9):
            for b in range(a+1, 10):
                for c in range(b+1, 11):
                    terms = (a, b, c)
                    choices = (range((limit-1)//e + 1) for e in terms)
                    sums = {i*a+j*b+k*c for i, j, k in product(*choices)}
                    assert forced(limit, terms) == {x for x in sums if x < limit}
                    count += 1
    print("136 examples and", count, "bounded sum comparisons passed")


if __name__ == "__main__":
    main()
