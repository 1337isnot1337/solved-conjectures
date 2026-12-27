"""Exact regression checks for the successive suffix loss bound."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from random import Random


def rate(m, g, delta, beta):
    """Loss when every g-set has a witness at threshold beta."""
    if m < 3*g + 2:
        return min(g + 1, m - g) * beta
    rho = min(delta, Q(beta - delta, g))
    return (g + 1)*beta + (m - 2*g - 2)*rho


def test_rates():
    checks = 0
    for g in range(1, 51):
        for m in range(g + 1, 5*g + 9):
            # Scale delta to 1 and test both sides of the proposed threshold.
            samples = {Q(0), Q(1, 3), Q(g, 2), Q(g), Q(2*g)}
            if m >= 3*g + 2:
                threshold = Q(g*(m - g - 1), m + g*g - g - 2)
                samples.update([threshold / 2, threshold, 2*threshold])
            for alpha in samples:
                beta = 1 + alpha
                value = rate(m, g, 1, beta)
                assert min(m, 1 + (m - 1)*alpha/g) <= value <= (m - g)*beta
                if m >= 3*g + 2:
                    assert (value >= m) == (alpha >= threshold)
                checks += 1
    print(f'{checks} arithmetic checks')


def test_examples():
    # Rank 15, in units of log z. The two possible recursive pivots
    # give losses 39 and 12. The earlier suffix estimate gives 33.
    assert rate(8, 2, 5, 13) == 47
    assert min(40, 47) == 40 > max(min(8*5, 3*13), min(6*5, 2*6)) == 39
    assert min(40, 6*13, 5 + 7*Q(8, 2)) == 33
    for g in range(2, 151):
        m, alpha, delta = (g + 1)**2, g*g, 2*g - 1
        c, beta = m - g, alpha + delta
        assert 3*g + 2 <= m
        assert Q(g*(m - g - 1), m + g*g - g - 2) == Q(alpha, delta)
        target = m*delta
        assert rate(m, g, delta, beta - 1) < target == rate(m, g, delta, beta)
        previous = min(target, c*beta, delta + (m - 1)*Q(alpha, g))
        assert target - previous == (m - 1)*(g - 1) > 0
        pivot_a = min(target, (g + 1)*beta)
        pivot_b = min(c*delta, 2*g*g)
        assert target - pivot_a == g*(g*g - 1) > 0
        assert pivot_a > pivot_b == 2*g*g >= 4*g
    print('Rank 15 and 149 square suffixes with strict improvements')


def test_pairs():
    # A pair earns one unit iff both its elements have been included.
    for g in (1, 3, 5, 7):
        m = 2*g + 2
        points = [1 << i for i in range(m)]
        pairs = [3 << i for i in range(0, m, 2)]
        w = [sum(s & pair == pair for pair in pairs) for s in range(1 << m)]
        assert w[-1] == g + 1 and max(w[:-1]) == g
        for y in range(1 << m):
            if y.bit_count() == g:
                assert any(not y & x and w[y | x] - w[y] == 1 for x in points)
    print('Odd gaps 1, 3, 5, 7 require all 2g+2 points for the block bound')


def test_safety():
    # In bits, n=32, A=4, B=2. Three of eight independent coordinates
    # have only B values. Every six-set contains one restricted point.
    m, g, delta, beta = 8, 2, 2, 4
    restricted = 0b111
    w = [beta*(s & restricted).bit_count() for s in range(1 << m)]
    for y in range(1 << m):
        if y.bit_count() == g:
            assert max(w[y | (1 << i)] - w[y] for i in range(m)) >= beta
    assert w[1] > delta and w[-1] == 12 < rate(m, g, delta, beta) == 14
    print('Removing the singleton bound permits loss 12 instead of 14 bits')


def bit_losses(m):
    """Each coordinate reports a subset of three independent bits."""
    for labels in combinations_with_replacement(range(1, 8), m):
        unions = [0] * (1 << m)
        for s in range(1, 1 << m):
            bit = s & -s
            unions[s] = unions[s ^ bit] | labels[bit.bit_length() - 1]
        yield [3*s.bit_count() - bits.bit_count() for s, bits in enumerate(unions)]


def rank_losses(m, rng):
    """Nonnegative sums of excesses above uniform matroid ranks."""
    for _ in range(90):
        w = [0] * (1 << m)
        for _ in range(1 + rng.randrange(7)):
            block = rng.randrange(1, 1 << m)
            rank = rng.randrange(block.bit_count())
            weight = 1 + rng.randrange(6)
            for s in range(1 << m):
                w[s] += weight * max(0, (s & block).bit_count() - rank)
        yield w


def test_loss():
    rng = Random(29)
    cases = subsets = blocks = closed = 0
    for m in range(2, 10):
        full = (1 << m) - 1
        points = [1 << i for i in range(m)]
        layers = [[s for s in range(1 << m) if s.bit_count() == j]
                  for j in range(m + 1)]
        for collection in (bit_losses(m), rank_losses(m, rng)):
            for w in collection:
                maxima = [max(w[s] for s in layer) for layer in layers]
                delta = maxima[1]
                for g in range(1, m):
                    beta = min(max(w[y | x] - w[y] for x in points if not x & y)
                               for y in layers[g])
                    if beta <= delta:
                        continue
                    cases += 1
                    eta = min(Q(beta, g + 1), Q(beta - delta, g))
                    for s in range(g, m + 1):
                        # Largest loss on a complement gives the least
                        # conditional loss among all s-element sets.
                        assert w[full] - maxima[m-s] >= s * eta
                        subsets += len(layers[s])
                    assert w[full] >= rate(m, g, delta, beta)
                    if m >= 2*g + 2:
                        assert maxima[2*g + 2] >= (g + 1)*beta
                        blocks += 1
                    if m <= 6:
                        witnesses = {y: sum(x for x in points
                                            if w[y | x] - w[y] >= beta)
                                     for y in layers[g]}
                        for p in range(1 << m):
                            if p.bit_count() <= g:
                                continue
                            if all(y & ~p or heads & p for y, heads in witnesses.items()):
                                assert w[p] >= min(p.bit_count() - g, g + 1)*beta
                                closed += 1
    print(f'{cases} witness systems, {subsets} remaining sets, '
          f'{blocks} blocks, {closed} closed sets')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    test_rates()
    test_examples()
    test_pairs()
    test_safety()
    test_loss()
