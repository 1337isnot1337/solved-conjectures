"""The six-row lemma for the eight-color case of Erdős 811.

Run with Python 3. No packages, input files, or floating point are used.
"""
from itertools import combinations, permutations

letters = tuple(range(8))
second = (1, 2, 0, 4, 5, 6, 7, 3)
fours = list(combinations(letters, 4))


def bad_pair(row, other):
    """Return True for a Latin pair that avoids all rainbow rectangles."""
    if any(row[j] == other[j] for j in letters):
        return False
    return all(len({r[j] for r in (row, other) for j in columns}) < 8
               for columns in fours)


def check(a):
    # A row r has prescribed core column r[a].  Its symmetry equation
    # with the identity holds automatically, and with second is tested here.
    choices = [r for r in permutations(letters)
               if r[second[a]] == second[r[a]]
               and bad_pair(r, letters) and bad_pair(r, second)]
    edges = {(r, s) for r, s in combinations(choices, 2)
             if r[s[a]] == s[r[a]] and bad_pair(r, s)}
    triangles = 0
    for u, v, w in combinations(choices, 3):
        if (u, v) in edges and (u, w) in edges and (v, w) in edges:
            triangles += 1
            for z in choices:
                if (u, z) in edges and (v, z) in edges and (w, z) in edges:
                    raise ValueError(("six rows", a, u, v, w, z))
    print(a, len(choices), len(edges), triangles)


if __name__ == "__main__":
    for representative in (0, 3):
        check(representative)
