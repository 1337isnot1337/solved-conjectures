"""Finite checks of the derangement moments and marked ordered-pair equations."""

from collections import Counter
from itertools import permutations
from math import comb, factorial, prod


def partitions(total, smallest=2):
    if total == 0:
        yield ()
    for part in range(smallest, total + 1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def first_moment(n, a):
    if 2 * a > n:
        return 0
    matchings = factorial(n) // (2**a * factorial(a) * factorial(n - 2 * a))
    return (-1)**a * matchings * (n - 2 * a - 1)


def coefficients(n, multiplier):
    """Coefficients of the signed 1, j and binom(j,2) giving the target."""
    scale = (multiplier + 1) // (n - 2)
    quadratic = scale % 2 if n % 2 == 0 else 0
    linear = (quadratic * (n - 5) * (n - 3) - scale) // 2
    constant = 1 - linear * (first_moment(n, 1) // (n - 1))
    if quadratic:
        constant -= quadratic * (first_moment(n, 2) // (n - 1))
    return constant, linear, quadratic


def multipliers(n):
    return n**3 - 6*n*n + 9*n - 3, -(n*n - n - 1)


def weight(n, cycles, coeffs):
    a, b, c = coeffs
    j = cycles.count(2)
    return (-1)**(n - 1 + n - len(cycles)) * (a + b*j + c*comb(j, 2))


def check_vectors(n):
    u = comb(n, 2) * (n - 3)
    for multiplier in multipliers(n):
        coeffs = coefficients(n, multiplier)
        mass = pairs = 0
        for cycles in partitions(n):
            size = factorial(n) // prod(k**a * factorial(a) for k, a in Counter(cycles).items())
            value = size * weight(n, cycles, coeffs)
            mass += value
            pairs += value * cycles.count(2)
        assert (mass, pairs) == (n - 1, multiplier*u)


def cycle_lengths(permutation):
    seen = set()
    lengths = []
    for i in range(len(permutation)):
        if i in seen:
            continue
        j = i
        length = 0
        while j not in seen:
            seen.add(j)
            length += 1
            j = permutation[j]
        lengths.append(length)
    return tuple(lengths)


def central_solution(n):
    v = coefficients(n, multipliers(n)[0])
    w = coefficients(n - 1, multipliers(n - 1)[1])
    result = Counter()
    for permutation in permutations(range(n)):
        cycles = cycle_lengths(permutation)
        fixed = cycles.count(1)
        if fixed == n:
            result[permutation] = 1
        elif fixed <= 1:
            reduced = tuple(k for k in cycles if k != 1)
            result[permutation] = weight(n - fixed, reduced, (v, w)[fixed])
    return result


def remove_large_agreements(solution, n):
    result = solution.copy()
    for level in range(n, 2, -1):
        for g, value in list(result.items()):
            fixed = [i for i, x in enumerate(g) if i == x]
            if not value or len(fixed) != level:
                continue
            selected = fixed[:4]
            if len(selected) == 3:
                selected.append(next(i for i in range(n) if i not in selected))
            del result[g]
            for h in permutations(range(4)):
                if h == (0, 1, 2, 3):
                    continue
                modified = list(g)
                for i, source in enumerate(h):
                    modified[selected[i]] = g[selected[source]]
                result[tuple(modified)] -= value * (-1)**(4 - len(cycle_lengths(h)))
    assert all(sum(i == x for i, x in enumerate(g)) <= 2 for g, v in result.items() if v)
    return result


def check_entries(solution, n):
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    rows = [Counter() for _ in pairs]
    for g, value in solution.items():
        if value:
            for row, (a, b) in zip(rows, pairs):
                row[g[a], g[b]] += value
    assert all(len(row) == len(pairs) and set(row.values()) == {1} for row in rows)
    return len(pairs)**2


if __name__ == "__main__":
    for n in range(3, 46):
        check_vectors(n)
    print("Verified 86 class-lattice vectors.")
    for n in range(4, 9):
        central = central_solution(n)
        marked = remove_large_agreements(central, n)
        entries = check_entries(central, n)
        assert check_entries(marked, n) == entries
        print(f"Order {n}: {entries} entries verified before and after marking.")
