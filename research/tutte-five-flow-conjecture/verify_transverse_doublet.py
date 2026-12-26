#!/usr/bin/env python3
"""Exact partition identities for a singly activated link of a doubled cycle."""

from itertools import combinations, permutations, product

from verify_bipartite_six_cut import normalize, rank
from verify_connected_seven_port import indicator, partitions


def through(word):
    return word[0] + word[1] == 5 and word[2] + word[3] == 5


def magnitude(value):
    return min(value % 5, -value % 5)


def six_ports():
    parts = partitions(6)
    words = [(1, 4, *tail) for tail in product(range(1, 5), repeat=4)
             if sum(tail) % 5 == 0]
    rows = {w: [indicator(w, part) for part in parts] for w in words}
    survivors = set()
    for old in (1, 2):
        for allowed in combinations(range(1, 5), 2):
            forbidden = []
            target = []
            for w in words:
                p, q, r, _ = w[2:]
                flux = (p + q) % 5
                if flux:
                    if pow(flux, -1, 5) not in allowed:
                        forbidden.append(rows[w])
                elif p == r and magnitude(p) == old:
                    target.append(rows[w])
                else:
                    forbidden.append(rows[w])
            if rank(forbidden + target) > rank(forbidden):
                survivors.add((old, allowed))
    assert len(parts) == 41 and len(words) == 52
    assert survivors == set(product((1, 2), ((1, 3), (2, 4))))
    return len(survivors)


def allows(left, right):
    if not through(left):
        return True
    flux = (right[0] + right[1]) % 5
    if not flux:
        return left[0] == left[2] and right[0] == right[2]
    return {left[0], -left[2] % 5} == {flux, 3 * flux % 5}


# Coefficients on lexicographically ordered orbits under the symmetries
# of both doublets preserving their two normalized active-flux rules.
WEIGHTS = (
    0, -4, -2, -6, 2, 0, 0, -2, -2, -6, -2, -6, 0, -2, 0, -2, 8,
    14, 0, 6, 6, 8, -2, 20, 26, 18, 0, 6, 6, 17, 0, 10, 1, 6, 0, 1,
    10, 6, 5, 0, 0, 0, -2, 0, -1, -4, -8, -12, -2, -7, 0, -18, -36,
    -17, -3, -18, -36, -18, -7, -13, -36, 18, 18, 15, 5, 18, 0, 0,
)


def eight_ports():
    parts = partitions(8)
    words = [(1, *tail) for tail in product(range(1, 5), repeat=7)
             if (1 + sum(tail)) % 5 == 0
             and (through((1, *tail[:3])) or through(tail[3:]))]
    forbidden = {
        w for w in words
        if not (allows(w[:4], w[4:]) and allows(w[4:], w[:4]))
    }
    target = {w for w in words if w not in forbidden and through(w[:4]) and through(w[4:])}
    pair_perms = [p for p in permutations(range(4)) if {p[0], p[1]} in ({0, 1}, {2, 3})]
    symmetries = []
    for left, right, swap in product(pair_perms, pair_perms, (False, True)):
        perm = tuple(i + 4 * swap for i in left) + tuple(i + 4 * (not swap) for i in right)
        if all((w in forbidden) == (normalize([w[i] for i in perm]) in forbidden) for w in words):
            symmetries.append(perm)

    def representative(w):
        return min(normalize([w[i] for i in perm]) for perm in symmetries)

    reps = {w: representative(w) for w in words}
    orbits = sorted(set(reps.values()))
    assert (len(words), len(parts), len(symmetries), len(orbits)) == (352, 715, 8, 68)
    coefficients = dict(zip(orbits, WEIGHTS, strict=True))
    weights = [coefficients[reps[w]] for w in words]
    assert len(target) == 4
    assert all(weight <= 0 for w, weight in zip(words, weights) if w not in forbidden)
    assert all(coefficients[reps[w]] == -36 for w in target)
    for part in parts:
        assert sum(weight * indicator(w, part) for w, weight in zip(words, weights)) == 0, part
    return len(parts)


def transverse_choices():
    # Use the first split at each of the two connectors as its index.
    # The two banks see opposite signs after negating one whole bank word.
    alphabet = tuple(product(range(3), repeat=2))
    fringe = {(0, alphabet[0])}
    visited = set(fringe)
    while fringe:
        next_fringe = {(1 - side, y) for side, x in fringe for y in alphabet
                       if x[0] != y[0] and x[1] != y[1]}
        fringe = next_fringe - visited
        visited |= fringe
    assert len(visited) == 18


if __name__ == "__main__":
    transverse_choices()
    surviving = six_ports()
    tested = eight_ports()
    print(f"18 transverse split states connected. Four of twelve six-port rows survive ({surviving}).")
    print(f"All {tested} integer partition identities pass on the 68 eight-port orbits.")
