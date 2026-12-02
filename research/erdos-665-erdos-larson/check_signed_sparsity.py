"""Finite exact checks for the sparse signed constructions."""

from collections import Counter
from itertools import combinations, permutations
from math import comb, perm


def marked_factors(n):
    if n == 2:
        return list(permutations(range(n)))
    odd = n if n % 2 else n - 1
    half = (odd + 1) // 2
    square = [[(i + j) * half % odd for j in range(odd)] for i in range(odd)]
    if n != odd:
        square.append([odd] * n)
        for i in range(odd):
            j = (i + 1) % odd
            symbol = square[i][j]
            square[i][j] = odd
            square[i].append(symbol)
            square[odd][j] = symbol
    return [tuple((row.index(s) + 1) % n for row in square) for s in range(n)]


def permutation_step(design, lower, n, strength):
    result = Counter({word + (n,): w for word, w in design.items()})
    for word, w in lower.items():
        result[word + (n,)] -= (n - strength) * w
        for a, b in enumerate(word):
            result[word[:a] + (n,) + word[a + 1 :] + (b,)] += w
    return {word: w for word, w in result.items() if w}


def check_words(design, n, strength):
    for indices in combinations(range(n), strength):
        image_counts = Counter()
        for word, w in design.items():
            image_counts[tuple(word[i] for i in indices)] += w
        assert len(image_counts) == perm(n, strength)
        assert set(image_counts.values()) == {1}


def edge(a, b):
    return tuple(sorted((a, b)))


def round_robin(m):
    for center in range(m - 1):
        yield frozenset(
            [edge(m - 1, center)]
            + [
                edge((center - d) % (m - 1), (center + d) % (m - 1))
                for d in range(1, m // 2)
            ]
        )


def matching_step(design, m):
    new_edge = {(m, m + 1)}
    result = Counter({word | new_edge: w for word, w in design.items()})
    for factor in round_robin(m):
        result[factor | new_edge] -= m - 4
        for a, b in factor:
            rest = factor - {(a, b)}
            for first, second in [(a, b), (b, a)]:
                result[rest | {edge(m, first), edge(m + 1, second)}] += 1
    return {word: w for word, w in result.items() if w}


def check_matchings(design, m):
    counts = Counter()
    for word, w in design.items():
        assert sorted(v for pair in word for v in pair) == list(range(m))
        for pair in combinations(sorted(word), 2):
            counts[pair] += w
    assert len(counts) == 3 * comb(m, 4)
    assert set(counts.values()) == {1}


def run():
    pairs = Counter(permutations(range(2)))
    triples = Counter(permutations(range(3)))
    for n in range(2, 20):
        if 3 <= n < 9:
            triples = permutation_step(triples, pairs, n, 3)
            check_words(triples, n + 1, 3)
        pairs = permutation_step(pairs, Counter(marked_factors(n)), n, 2)
        check_words(pairs, n + 1, 2)
        if n >= 3:
            assert all(
                sum(b == (i + 1) % (n + 1) for i, b in enumerate(word)) <= 2
                for word in pairs
            )
        negative = [(h, -w) for h, w in pairs.items() if w < 0]
        if negative:

            def energy(g):
                return sum(
                    w * (sum(a == b for a, b in zip(g, h)) - 1) ** 2
                    for h, w in negative
                )

            assert any(7 * energy(g) >= n + 1 for g, w in pairs.items() if w > 0)
    print("Ordered pairs through order 20, marked support at 4–20, triples at 4–9.")

    matchings = Counter(round_robin(4))
    check_matchings(matchings, 4)
    for m in range(4, 22, 2):
        matchings = matching_step(matchings, m)
        check_matchings(matchings, m + 2)
    print("All disjoint-edge equations at every even order from 4 through 22.")

    # Matrix seven times the corrected three-vertex path, center first.
    corrected = ((8, 6, 6), (6, 8, 1), (6, 1, 8))
    for vector, eigenvalue in [((3, -2, -2), 0), ((0, 1, -1), 7), ((4, 3, 3), 17)]:
        assert [sum(a * b for a, b in zip(row, vector)) for row in corrected] == [
            eigenvalue * b for b in vector
        ]
    print(
        "Sharp matrix correction and all three eigenvalues checked over the integers."
    )


if __name__ == "__main__":
    run()
