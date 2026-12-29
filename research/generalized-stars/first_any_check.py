"""Checks of the arrow argument, singleton lemma, parity construction and comparisons."""
from itertools import combinations, combinations_with_replacement, product


def digraphs():
    # Select one arrow out of each point. A length-two path on
    # three distinct points or two disjoint arrows pay two costs.
    count = 0
    for n in range(3, 8):
        choices = [tuple(j for j in range(n) if i != j) for i in range(n)]
        for arrows in product(*choices):
            if not any(len({i, y, arrows[y]}) == 3 for i, y in enumerate(arrows)):
                assert all(arrows[y] == i for i, y in enumerate(arrows))
                assert n % 2 == 0
                j = next(i for i in range(n) if i not in (0, arrows[0]))
                assert len({0, arrows[0], j, arrows[j]}) == 4
            count += 1
    return count


def direct(n, a, d):
    # Enumerate the relation on three pairs explicitly.
    coords = tuple(range(6))
    tuples = []
    for group in range(a):
        for values in product(range(n), repeat=3):
            for sums in product(range(d*group, d*(group+1)), repeat=3):
                tuples.append(tuple(x for v, s in zip(values, sums)
                                    for x in (v, (s-v) % n)))
    assert len(tuples) == len(set(tuples)) == n**3 * a * d**3

    def support(start, target):
        fibers = {}
        for row in tuples:
            key = tuple(row[i] for i in start)
            fibers.setdefault(key, set()).add(row[target])
        return max(map(len, fibers.values()))

    count = 0
    from_one = {(x,y): support((x,), y)
                for x in coords for y in coords if x != y}
    for known in combinations(coords, 3):
        suffix = [i for i in coords if i not in known]
        second = min(support(known, y) for y in suffix)
        for x in known:
            assert (second <= d
                    or any(from_one[x,y] <= a for y in known if y != x)
                    or any(from_one[x,y] <= a*d for y in suffix))
            count += 1
    return count


def parity_checks():
    count = 0
    for b in range(3, 102, 2):
        for complete in range(b//2+1):
            single = b-2*complete
            assert single >= 1
            for prefix_type in ('paired', 'single'):
                if prefix_type == 'paired' and not complete:
                    continue
                assert complete >= 1 or (single == b and prefix_type == 'single')
                count += 1
        for size in range(1, b):
            filled = size + (size % 2 == 0)
            use = (b-filled)//2
            assert filled + 2*use == b and use <= b-size
            assert filled > size or use >= 1
            count += 1
        # Exponents in the example after dividing by n^r.
        old = min((b+1)*b, 2*(b*b+b), b*(b+1))
        new = b*b+b-1
        assert new+1 == old
    return count


def shifted_rows(h):
    # Inspect all h+1 rows J_i on h columns for h=c-2.
    # A nonempty entry forces a subfamily of cost c.
    count = 0
    for rows in combinations_with_replacement(range(1 << h), h+1):
        if not any(rows):
            continue
        states = [(0, 0)]
        for row in rows:
            states += [(k+1, x | row) for k, x in states]
        assert any(k + x.bit_count() == h+2 for k, x in states)
        count += 1
    return count


def after_middle():
    # Integer exponents n/D=2^x, A=2^y, B=2^z.
    # Divide the estimates by n^r, then compare minus log_2.
    count = 0
    for b in range(2, 31):
        for c in range(1, b+1):
            s = min(b+1, b+c-1)
            for x, y, z in product(range(1, 6), repeat=3):
                loss = min(s*x, 2*(x+z), c*(x+y))
                if b == 2:
                    loss = min(loss, 2*x+z)
                if c == b:
                    assert b*x + z >= loss
                elif c == 1:
                    assert s == b-c+1
                else:
                    k = b-c+1
                    assert k*x + (c-1)*(x+y) >= loss
                    assert b+c-1-(k+1) == 2*c-3
                    assert (k+1) + (c-1) == s
                    assert b+c-(c+1)-(c-1) == b-c
                count += 1
    return count


def endpoint():
    # All five choices of the last coordinate must work.
    n, r, b = 13, 5, 3
    projections = [{} for _ in range(r)]
    total = 0
    for x in product(range(n), repeat=r):
        if sum(x) % n >= b:
            continue
        total += 1
        for i, counts in enumerate(projections):
            fixed = x[:i] + x[i+1:]
            counts[fixed] = 1 + counts.get(fixed, 0)
    for counts in projections:
        assert len(counts) == n**(r-1) and set(counts.values()) == {b}
    assert total == n**(r-1)*b == 85683
    return total


def compare_terms():
    # Evaluate both examples without using the Lean definitions.
    n, a, b = 2**31, 2, 2**25
    base = max(n**4*(a*b)**6, n**8*a**2, n**5*b**5)
    paired = n**5*a*b**5
    assert paired == 2*base == 2**281
    assert 13*6**4 < 13**4*3 and 13**3*2**2 < 13**4*3
    return paired // base


if __name__ == '__main__':
    print('Directed choices', digraphs())
    print('Shifted row multisets', sum(shifted_rows(h) for h in range(5)))
    print('Direct tests', sum(direct(*trial) for trial in ((5,2,2),(7,2,3),(7,3,2))))
    print('Pair patterns and padding', parity_checks())
    print('Parameter checks', after_middle())
    print('Cyclic sum at rank five', endpoint())
    print('Gain at rank ten', compare_terms())
