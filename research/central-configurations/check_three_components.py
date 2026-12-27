"""Finite cross-checks of the six-label contact argument.

The three coefficient edges are (0,1), (2,3), (4,5). This enumerates
coordinate partitions, not valuations or configurations. Its inputs include
the four-label theorem and, for one check, the simultaneous cycle argument.
"""

from collections import Counter
from itertools import combinations, product


A, B, D = (0, 1), (2, 3), (4, 5)
GROUPS = (A, B, D)
AB, AD, BD = [frozenset(combinations(u + v, 2))
              for u, v in combinations(GROUPS, 2)]
RECTANGLES = (AB, AD, BD)


def partitions(n, word=()):
    if len(word) == n:
        yield word
        return
    for label in range(max(word, default=-1) + 2):
        yield from partitions(n, word + (label,))


def test_ordinary_signs(edges):
    # Parallel pairs are ruled out in the proof. Any longer simple cycle
    # uses four distinct pairs, because at most four are available.
    assert len(edges) <= 4
    if len(edges) != 4:
        return
    for plus in combinations(edges, 2):
        delta = [0] * 6
        for edge in edges:
            for i in edge:
                delta[i] += 1 if edge in plus else -1
        assert any(delta[i] != delta[j] for i, j in GROUPS)


def possible_column(edges):
    for rect in RECTANGLES:
        counts = Counter(i for pair in edges & rect for i in pair)
        if max(counts.values(), default=0) > 1:
            return False
    return len(edges & AB) == 1


def main():
    all_columns = [frozenset((i, j) for i, j in combinations(range(6), 2)
                             if word[i] == word[j]) for word in partitions(6)]
    assert len(set(all_columns)) == len(all_columns) == 203
    columns = list(filter(possible_column, all_columns))
    for edges in columns:
        test_ordinary_signs(edges)

    cases = Counter()
    for left, right in product(columns, repeat=2):
        if left & right:
            continue
        contacts = left | right
        # The two contacts on A,B must be a path, not a matching.
        if len(set().union(*(contacts & AB))) != 3:
            continue
        cases["same-sign path"] += 1
        # At a point of equal lower heights for all six labels, contacts
        # joining distinct coefficient pairs occupy only one column.
        if left.difference(GROUPS) and right.difference(GROUPS):
            continue
        cases["cross contacts in one column"] += 1
        assert A in contacts or B in contacts
        for rect in (AD, BD):
            if len(contacts & rect) >= 3:
                # A four-auxiliary cycle would forbid internal contacts.
                assert (contacts & rect).intersection(GROUPS)
    assert cases["cross contacts in one column"] > 0
    assert cases["same-sign path"] > cases["cross contacts in one column"]
    print("coordinate partitions", len(all_columns))
    print("admissible columns", len(columns))
    for label, count in cases.items():
        print(label, count)


if __name__ == "__main__":
    main()
