"""Finite checks for the second saving and the optimizing pivot assignments."""

from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_multi.py")))
users, check_graph = tools["users"], tools["check_graph"]


def star_graph(r, m, k):
    target = [1, *([0] * (k - 1))]
    groups = users(r, m, target)
    for i, j in combinations(range(1, k), 2):
        alphabet = [a for a in range(1, r) if a not in (i, j)]
        for s in range(m):
            for letters in product(alphabet, repeat=m - 1):
                word = [(a,) for a in letters]
                word.insert(s, (i, j))
                groups[0].append((tuple(word), {0, i, j}))
    gain = comb(k - 1, 2) * m * (r - 3)**(m - 1)
    assert len(groups[0]) == (r - 1)**m + gain
    return check_graph(r, m, target, groups, k * (r - 2)**m + gain)


def assignments(k):
    """Enumerate all functions with no fixed points."""
    choices = [[j for j in range(k) if j != i] for i in range(k)]
    count = 0
    for target in product(*choices):
        indegrees = [target.count(h) for h in range(k)]
        coefficient = sum(comb(v, 2) for v in indegrees)
        assert coefficient <= comb(k - 1, 2)
        assert (coefficient == comb(k - 1, 2)) == (max(indegrees) == k - 1)
        count += 1
    return count


if __name__ == "__main__":
    samples = [star_graph(r, m, k) for r, m, k in [
        (4, 2, 3), (4, 2, 4), (4, 3, 4),
        (5, 2, 3), (5, 2, 4), (5, 2, 5), (5, 3, 3),
        (6, 2, 3), (6, 2, 4), (6, 2, 5), (6, 2, 6),
    ]]
    print("Star assignments", len(samples), "largest order", max(n for n, _ in samples),
          "omitted pairs", sum(c for _, c in samples))
    print("Functions checked", sum(assignments(k) for k in range(3, 8)))
