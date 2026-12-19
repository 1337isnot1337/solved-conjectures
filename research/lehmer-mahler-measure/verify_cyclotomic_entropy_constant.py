"""Verify the finite entropy estimates for distinct roots of unity."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import factorial, isqrt, prod


@cache
def log_bounds(integer):
    """Enclose a logarithm by exact rationals using correctly rounded Decimal.ln."""
    if integer == 1:
        return Fraction(0), Fraction(0)
    with localcontext() as context:
        context.prec = 35
        value = Decimal(integer).ln()
        return Fraction(value.next_minus()), Fraction(value.next_plus())


def initial_entropy_per_site():
    # Use the basis 1, omega of Q(omega), with 1 + omega + omega^2 = 0.
    counts = Counter({(0, 0): 1})
    for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]:
        shifted = {(x + dx, y + dy): ways for (x, y), ways in counts.items()}
        counts.update(shifted)

    points = list(counts)
    assert len(points) == 19 and sum(counts.values()) == 2**6
    fiber_histogram = Counter()
    for sample in combinations_with_replacement(points, 5):
        # All ordered samples in this permutation orbit have the same fiber size.
        x0, y0 = sample[0]
        offsets = [(x - x0, y - y0) for x, y in sample]
        fiber_size = sum(
            prod(counts[x + dx, y + dy] for dx, dy in offsets) for x, y in points
        )
        arrangements = factorial(5) // prod(factorial(n) for n in Counter(sample).values())
        word_count = arrangements * prod(counts[point] for point in sample)
        fiber_histogram[fiber_size] += word_count

    assert sum(fiber_histogram.values()) == 2**30
    conditional = sum(
        frequency * log_bounds(size)[1] for size, frequency in fiber_histogram.items()
    ) / 2**30
    return log_bounds(2)[0] - conditional / 30


def cost_at_ratio(numerator, denominator):
    # f(log b) = (1 + log(pi/6) + log(1 + 3b))/2, with pi < 22/7.
    return (
        1 + log_bounds(22)[1] - log_bounds(42)[0]
        + log_bounds(denominator + 3 * numerator)[1] - log_bounds(denominator)[0]
    ) / 2


def accumulated_cost():
    rank_fraction = Fraction(1)
    mean_sum = Fraction(0)
    variance = Fraction(0)
    cost = Fraction(0)
    second_moment = Fraction(0)
    for k in range(1, 317):
        log_ratio = log_bounds(k + 1)[1] - log_bounds(k)[0]
        second_moment += log_ratio**2
        prime = k + 1
        if any(prime % t == 0 for t in range(2, isqrt(prime) + 1)):
            continue

        if prime >= 7:
            mean_upper = mean_sum - log_bounds(prime)[0]
            # Verify b >= exp(mean_upper) by comparing intervals for the logs.
            hundredths = next(
                j for j in range(1, 101)
                if log_bounds(j)[0] - log_bounds(100)[1] >= mean_upper
            )
            cost += rank_fraction / prime * (cost_at_ratio(hundredths, 100) + variance / 16)

        mean_sum += log_bounds(prime)[1] / k
        variance += second_moment / k - (log_bounds(prime)[0] / k)**2
        rank_fraction *= Fraction(k, prime)
    return cost, rank_fraction, variance


def main():
    initial = initial_entropy_per_site()
    cost, rank_fraction, variance = accumulated_cost()
    # For q > 317 the next prime is 331. Rosser--Schoenfeld gives this mean bound.
    tail_mean = -Fraction(57, 100) + 1 / (2 * log_bounds(319)[0])
    assert tail_mean < log_bounds(5)[0] - log_bounds(8)[1]
    assert not any(all(n % t for t in range(2, isqrt(n) + 1)) for n in (318, 319))
    tail = rank_fraction * (cost_at_ratio(5, 8) + (variance + 1) / 16)
    assert initial > Fraction(4109, 10000)
    assert cost < Fraction(128, 1000)
    assert tail < Fraction(78, 1000)
    assert initial - cost - tail > Fraction(1, 5)
    binary_entropy_upper = log_bounds(20)[1] - Fraction(19, 20) * log_bounds(19)[0]
    assert binary_entropy_upper < Fraction(1, 5)
    print("H30/30 > 0.4109")
    print("Loss through 317 < 0.128, remaining loss < 0.078")
    print("Certified entropy per site > 1/5 and binary entropy at 1/20 < 1/5")


if __name__ == "__main__":
    main()
