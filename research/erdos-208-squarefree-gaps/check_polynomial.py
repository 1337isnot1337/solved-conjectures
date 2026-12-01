"""Check the cubic divisibility and the variable square construction exactly."""

from fractions import Fraction
from math import lcm, prod
from random import Random


def valuation(value, prime):
    value = abs(value)
    assert value != 0
    exponent = 0
    while value % prime == 0:
        exponent += 1
        value //= prime
    return exponent


def check_cubic_divisibility():
    rng = Random(208)
    for _ in range(1600):
        prime = rng.choice((2, 3, 5, 7, 11))
        b, d = (rng.choice([a for a in range(1, 31) if a % prime]) for _ in range(2))
        r = Fraction(rng.randint(-100, 100), b)
        s = r + Fraction(prime ** rng.randint(1, 5), d)
        # An antiderivative of (T-r)(T-s), cleared of all denominators.
        cubic = Fraction(1, 3)
        quadratic = -(r + s) / 2
        linear = r * s
        constant = lcm(*(term.denominator for term in (cubic, quadratic, linear)))
        value = lambda t: constant * (cubic * t**3 + quadratic * t**2 + linear * t)
        difference = 2 * (value(s) - value(r))
        exponent = valuation(difference.numerator, prime) - valuation(difference.denominator, prime)
        assert exponent >= 3 * valuation((s - r).numerator, prime)


def build_evaluator(offsets):
    slopes = [lcm(*range(1, len(offsets) + 1)) * i for i in range(1, len(offsets) + 1)]
    selectors = []
    for slope in slopes:
        others = [other for other in slopes if other != slope]
        inverse = 1 / prod(Fraction(other, slope) - 1 for other in others)
        exponent = 0
        while inverse.denominator != 1:
            inverse *= slope
            exponent += 1
        selectors.append((int(inverse), exponent, others))

    def evaluate(t):
        selectors_at_t = [c * t**exponent * prod(s*t - 1 for s in others) for c, exponent, others in selectors]
        return -sum(offset * (3 * value**2 - 2 * value**3) for offset, value in zip(offsets, selectors_at_t))

    return slopes, evaluate


def check_prescribed_constant(primes, offsets):
    differences = [abs(p-q) for i, p in enumerate(primes) for q in primes[:i]]
    slope = lcm(*differences)
    selectors = []
    for p in primes:
        others = [q for q in primes if q != p]
        value_at_root = prod(p-q for q in others)
        exponent = 0
        while slope**exponent % value_at_root:
            exponent += 1
        coefficient = slope**exponent // value_at_root
        inverse = pow(p, -1, slope)
        intercept = (1-inverse*p)//slope
        selectors.append((coefficient, exponent, inverse, intercept, others))

    def base(t):
        def selector(data):
            c, exponent, inverse, intercept, others = data
            return c * (intercept+inverse*t)**exponent * prod(slope*t-q for q in others)

        values = map(selector, selectors)
        return -sum(offset*(3*v*v-2*v**3) for offset, v in zip(offsets, values))

    modulus = prod(p*p for p in primes)
    target = sum(-offset * (modulus//(p*p)) * pow(modulus//(p*p), -1, p*p)
                 for p, offset in zip(primes, offsets)) % modulus
    difference = target-base(0)
    delta, remainder = divmod(difference, modulus)
    assert remainder == 0

    checked = 0
    for t in range(12):
        value = base(t) + delta*prod((slope*t-p)**2 for p in primes)
        if t == 0:
            assert value == target
        for p, offset in zip(primes, offsets):
            assert (value+offset)%(slope*t-p)**2 == 0
            checked += 1
    return checked


def main():
    check_cubic_divisibility()
    congruences = 0
    for size in range(2, 10):
        offsets = [2*i - (i % 3) for i in range(size)]
        slopes, evaluate = build_evaluator(offsets)
        for slope, offset in zip(slopes, offsets):
            assert evaluate(Fraction(1, slope)) == -offset
        for t in range(2, 22):
            value = evaluate(t)
            for slope, offset in zip(slopes, offsets):
                assert (value + offset) % (slope*t - 1)**2 == 0
                congruences += 1
    for primes in ((5, 7), (11, 13, 17, 19), (29, 31, 37, 41, 43, 47, 53)):
        congruences += check_prescribed_constant(primes, list(range(len(primes))))
    print(f"1,600 exact cubic-valuation checks and {congruences} square-divisibility checks passed")


if __name__ == "__main__":
    main()
