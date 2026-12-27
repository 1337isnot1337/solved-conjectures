"""Exact consistency tests for the ordered-twig calculation."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

import check_spine_transfer as reference


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def polynomial_values(degree, h, points, v):
    """Use the spectral representation of Z to obtain X_1 through X_degree."""
    weights = [-1] + [h * a for a in v]
    lambdas = [0] + [1 + h * z for z in points]
    vector = [1] * len(weights)
    result = [None]
    for _ in range(degree):
        moment = sum(a * b for a, b in zip(vector, weights))
        result.append(moment)
        vector = [a * b - moment for a, b in zip(lambdas, vector)]
    return result


def coefficients(samples):
    """Recover the polynomial at equally spaced arguments 0,1,... by differences."""
    result = [Fraction(0)] * len(samples)
    basis = [Fraction(1)]
    while samples:
        for i, b in enumerate(basis):
            result[i] += b * samples[0]
        samples = [b - a for a, b in zip(samples, samples[1:])]
        k = len(basis)
        basis = [(a - (k - 1) * b) / k
                 for a, b in zip([0] + basis, basis + [0])]
    return result


def transfer(word, points, v):
    """Apply the leading matrices, with all letters multiplied by a marker."""
    def expectation(row):
        return sum(a * b for a, b in zip(row, v))

    def evaluate(marker):
        row = points.copy()
        for d in reversed(word):
            avg = expectation(row)
            row = [z * b + marker * d * (b - avg) for z, b in zip(points, row)]
        return expectation([z * b for z, b in zip(points, row)])

    return coefficients([evaluate(k) for k in range(len(word) + 1)])


def one_and_two(word):
    """The two moment polynomials, preserving all repeated factors."""
    n = len(word)
    one, two = Counter(), Counter()

    def term(*indices):
        return tuple(sorted(i for i in indices if i))

    for i, a in enumerate(word, 1):
        one[n + 1,] += a
        one[term(i, n + 1 - i)] -= a
        for j, b in enumerate(word[i:], i + 1):
            two[n,] += a * b
            two[term(i, n - i)] -= a * b
            two[term(j - 1, n + 1 - j)] -= a * b
            two[term(i, j - i - 1, n + 1 - j)] += a * b
    return one, two


def check_moments(word, points, v, actual):
    m = [sum(a * z**j for z, a in zip(points, v))
         for j in range(len(word) + 3)]
    for i, terms in enumerate(one_and_two(word), 1):
        if i > len(word):
            break
        value = sum(c * prod(m[j] for j in powers) for powers, c in terms.items())
        require(actual[i] == value, ("moments", word, i))


def check_forests(tree, word):
    n = len(word)
    points = list(range(2, n + 5))
    v = [1] * (n + 2) + [-n - 1]
    require(sum(v) == 1 and len(points) == len(v), "weights")
    forests = reference.forests(tree)
    samples = []
    for h in range(len(tree) + 1):
        x = polynomial_values(len(tree), h, points, v)
        samples.append(sum(c * prod(x[j] for j in parts) for parts, c in forests.items()))
    # Each X_j has degree at most j, so interpolation through the order suffices.
    poly = coefficients(samples)
    leading = transfer(word, points, v)
    require(not any(poly[:n+3]) and poly[n+3] == sum(leading), ("expansion", tree))
    check_moments(word, points, v, leading)
    return sum(forests.values())


def signature(word):
    return tuple(tuple(sorted((p, c) for p, c in q.items() if c))
                 for q in one_and_two(word))


def main():
    stats = Counter()
    for tree in reference.trees(12):
        hubs = {i for i, adj in enumerate(tree) if len(adj) == 3}
        if len(hubs) < 2:
            continue
        edges = reference.reduce_tree(tree)
        shape = reference.bag_test(edges, hubs, reference.edge_polynomial(edges, hubs))
        if shape is None:
            continue
        lengths, bags = shape
        word = tuple(b[0] for b in bags[1:-1])
        stats["forests"] += check_forests(tree, word)
        stats["path trunks"] += 1
        stats["uneven trunks"] += len(set(lengths)) > 1
    for n in range(1, 10):
        seen = {}
        for word in product((1, 2, 3), repeat=n):
            if word > word[::-1]:
                continue
            key = signature(word)
            require(key not in seen, ("different words", word, seen.get(key)))
            seen[key] = word
            require(key == signature(word[::-1]), ("reflection", word))
            stats["words up to reversal"] += 1
        require(len(seen) == (3**n + 3**((n+1)//2))//2, ("class count", n))
    for n in range(2, 16):
        points, v = list(range(2, n + 5)), [1] * (n + 2) + [-n - 1]
        for a in (2, 5, 7):
            word = tuple(1 + (i*i + i*a + 3) % 11 for i in range(n))
            check_moments(word, points, v, transfer(word, points, v))
            stats["additional moment checks"] += 1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
