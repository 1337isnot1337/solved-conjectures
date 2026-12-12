"""Exact finite checks for signed relation supports and their Hamming bounds."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import product
from math import factorial


def remainder(coefficients, modulus):
    """Coefficients are ascending. Pad the unique monic remainder to its degree."""
    degree = len(modulus) - 1
    assert modulus[-1] == 1
    values = list(coefficients)
    for index in range(len(values) - 1, degree - 1, -1):
        leading = values[index]
        if leading:
            for j in range(degree):
                values[index - degree + j] -= leading * modulus[j]
    return tuple((values[:degree] + [0] * degree)[:degree])


def power_vectors(length, modulus):
    degree = len(modulus) - 1
    current = (1,) + (0,) * (degree - 1)
    result = []
    for _ in range(length):
        result.append(current)
        tail = current[-1]
        current = tuple(
            (current[j - 1] if j else 0) - tail * modulus[j]
            for j in range(degree)
        )
    return result


def cube_radius(length, subset):
    distances = dict.fromkeys(subset, 0)
    queue = deque(subset)
    while queue:
        top = queue.popleft()
        for bit in range(length):
            neighbor = top ^ (1 << bit)
            if neighbor not in distances:
                distances[neighbor] = distances[top] + 1
                queue.append(neighbor)
    assert len(distances) == (1 << length)
    return max(distances.values())


def check_supports(modulus, length):
    powers = power_vectors(length, modulus)
    zero = (0,) * (len(modulus) - 1)
    fibers = {zero: [0]}
    for bit, power in enumerate(powers):
        enlarged = defaultdict(list)
        for value, masks in fibers.items():
            enlarged[value].extend(masks)
            translated = tuple(x + y for x, y in zip(value, power))
            enlarged[translated].extend(mask | (1 << bit) for mask in masks)
        fibers = enlarged

    collision_masks = {
        a ^ b for masks in fibers.values() for a in masks for b in masks
    }
    signed_masks = {
        sum(1 << i for i, digit in enumerate(word) if digit)
        for word in product((-1, 0, 1), repeat=length)
        if remainder(word, modulus) == zero
    }
    assert collision_masks == signed_masks
    largest = max(fibers.values(), key=len)
    fiber_masks = {a ^ b for a in largest for b in largest}
    radius = cube_radius(length, signed_masks)
    fiber_radius = cube_radius(length, fiber_masks)
    assert radius <= fiber_radius

    # Prove the logarithmic estimate using rational lower bounds for log(1/p).
    inverse_p = Fraction(1 << length, len(largest))
    z = (inverse_p - 1) / (inverse_p + 1)
    term = z
    partial = Fraction()
    for j in range(256):
        partial += 2 * term / (2 * j + 1)
        if fiber_radius**2 <= 2 * length * partial:
            break
        term *= z * z
    else:
        raise AssertionError("finite log certificate did not reach the radius")
    return len(signed_masks), len(largest), radius, fiber_radius


def check_signed_fiber_injection():
    modulus = (-1, -1, 1)
    n = 5
    representatives = {}
    for word in product(range(8), repeat=n):
        representatives.setdefault(remainder(word, modulus), word)
    fibers = defaultdict(list)
    for word in product((-1, 0, 1), repeat=n):
        fibers[remainder(word, modulus)].append(word)
    # Exercise recovery when several signed words share a nonzero evaluation.
    value = max((z for z in fibers if any(z)), key=lambda z: len(fibers[z]))
    signed_fiber = fibers[value]
    assert len(signed_fiber) > 1
    images = set()
    for representative in representatives.values():
        for signed in signed_fiber:
            combined = tuple(x + y for x, y in zip(representative, signed))
            assert all(-1 <= x <= 8 for x in combined)
            evaluation = remainder(combined, modulus)
            key = tuple(x - y for x, y in zip(evaluation, value))
            recovered = representatives[key]
            assert recovered == representative
            assert tuple(x - y for x, y in zip(combined, recovered)) == signed
            images.add(combined)
    assert len(images) == len(representatives) * len(signed_fiber) <= 10**n
    return len(representatives), len(signed_fiber), len(images)


def check_degree_drop_and_lanes():
    # alpha^2=phi, where phi^2=phi+1 and Norm(phi)=-1. Thus phi is not a
    # square in Q(phi), and Q(alpha) has basis 1,alpha,alpha^2,alpha^3.
    quartic = (-1, 0, -1, 0, 1)
    quadratic = (-1, -1, 1)
    assert remainder((0, 1, -1), quadratic) == (-1, 0)  # phi*(1-phi)
    k = 1
    while True:
        # For even k, gamma=phi^(k/2) is irrational by its positive
        # coefficient of phi, so Q(gamma)=Q(phi) has relative index two.
        exponent = k // 2 if k > 1 else 1
        constant, linear = remainder([0] * exponent + [1], quadratic)
        assert linear > 0
        lower, upper = constant + linear, constant + 2 * linear  # 1<phi<2
        if lower >= 64:
            break
        assert upper < 64
        k *= 2
    assert k == 32
    e, n = 2, 3
    gamma = (constant, linear)
    trace = 2 * constant + linear
    norm = constant**2 + constant * linear - linear**2
    assert norm == 1 and trace > 64 and trace**2 - 4 * norm == 5 * linear**2
    gamma_polynomial = (norm, -trace, 1)

    powers = power_vectors(n * k, quartic)
    lane_words = list(product((-1, 0, 1), repeat=n))
    pairs_by_value = defaultdict(list)
    for left, right in product(lane_words, repeat=e):
        coefficients = [0] * (n * k)
        for j, (a, b) in enumerate(zip(left, right)):
            coefficients[k * j:k * j + e] = (a, b)
        evaluated = remainder(coefficients, quartic)
        lanes = []
        for word in (left, right):
            u, v = remainder(word, gamma_polynomial)
            lanes.append((u + v * gamma[0], v * gamma[1]))
        assert evaluated == (lanes[0][0], lanes[1][0], lanes[0][1], lanes[1][1])
        pairs_by_value[evaluated].append((left, right))
    # At this large power both individual evaluations are in fact injective.
    assert len(pairs_by_value) == 3**(n * e)
    assert max(map(len, pairs_by_value.values())) <= 2**(n * e // 2)

    # The shifted quartic relations at i=28,29 give simultaneous nonzero
    # completions in both lanes when the four outside signs are fixed.
    outside = (28, 29, 30, 31)
    successes = 0
    both_lanes_used = False
    for tags in product((-1, 0, 1), repeat=len(outside)):
        target = tuple(
            -sum(digit * powers[i][j] for i, digit in zip(outside, tags))
            for j in range(4)
        )
        matches = pairs_by_value.get(target, [])
        assert len(matches) <= 2**(n * e // 2)
        successes += bool(matches)
        both_lanes_used |= any(any(a) and any(b) for a, b in matches)
    assert both_lanes_used and 0 < successes < 3**len(outside)
    return k, len(pairs_by_value), successes


def check_entropy_constants():
    # Lower bounds for exp(8) and exp(9) certify the two logarithmic losses.
    for exponent, lower in ((8, 2000), (9, 7000)):
        assert sum(Fraction(exponent**j, factorial(j)) for j in range(21)) > lower
    assert Fraction(1, 100) + Fraction(21, 512) < Fraction(1, 10)
    # exp(1/5) < sum (1/5)^j = 5/4 < (8 sqrt(2)/10)^2.
    assert Fraction(5, 4) < Fraction(32, 25)
    assert Fraction(1, 4 * 6) == Fraction(1, 24)  # log(64)=6 log(2)


if __name__ == "__main__":
    for modulus, length in [
        ((1, 1), 8), ((-1, -1, 1), 8), ((-1, -1, 0, 1), 6),
        ((-1, 0, -1, 0, 1), 9), ((1, -65, 1), 7),
    ]:
        result = check_supports(modulus, length)
        if modulus == (-1, -1, 0, 1):
            # The full support can be strictly closer than one largest fiber.
            assert result == (8, 4, 2, 3)
        print("modulus, length, (supports, largest fiber, two radii)",
              modulus, length, result)
    print("eight-digit representatives, signed multiplicity, sums",
          check_signed_fiber_injection())
    print("first power, two-lane totals, admissible outside words",
          check_degree_drop_and_lanes())
    check_entropy_constants()
    print("All rational entropy margins passed.")
