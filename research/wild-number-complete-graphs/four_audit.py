"""Check component counts by separating components free of marks.

This program reads the fixed-width integers in WildFourthStore.lean
directly. It needs neither the grid construction nor four_costs.py.
"""
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

EMPTY = (0,)*6


@cache
def free(edges, marks):
    """All fillings divided by permutations of the rows of each type."""
    a, b, c, d, e, f = edges
    slots = (2*a+b+c, b+2*d+e, c+e+2*f)
    sizes = tuple(x+sum(m[j] for m in marks) for j, x in enumerate(slots))
    rows = []
    for j, x in enumerate(sizes):
        n = 4*x + sizes[(j+1) % 3] - 2*sizes[(j+2) % 3]
        if n % 9 or not 0 <= n <= 27:
            return 0
        rows.append(n//9)
    return prod(map(factorial, sizes))//prod(map(factorial, rows))


@cache
def halves(edges):
    return [(s, tuple(a-b for a, b in zip(edges, s)), prod(
        comb(a, b) for a, b in zip(edges, s)))
            for s in product(*(range(i+1) for i in edges))]


@cache
def covered(edges, marks):
    """Every component contains at least one marked group."""
    total = free(edges, marks)
    if not total:
        return 0
    # Remove exactly the union of components with no marks.
    for a, b, n in halves(edges):
        if a != EMPTY and free(a, ()):
            total -= n*free(a, ())*covered(b, marks)
    assert total >= 0
    return total


@cache
def apart(edges, marks):
    """Every component contains exactly one of these groups."""
    if len(marks) == 1:
        return covered(edges, marks)
    if not free(edges, marks):
        return 0
    return sum(n*covered(a, marks[:1])*apart(b, marks[1:])
               for a, b, n in halves(edges) if free(a, marks[:1]))


def count(edges, marks):
    total = covered(edges, marks)
    if len(marks) == 1:
        return total
    if len(marks) == 2:
        return total-apart(edges, marks)
    assert len(marks) == 3
    # With three groups count each split into two components once.
    # Three components occur three times in this subtraction.
    for i, m in enumerate(marks):
        others = marks[:i]+marks[i+1:]
        total -= sum(n*covered(a, (m,))*covered(b, others)
                     for a, b, n in halves(edges) if free(a, (m,)))
    return total + 2*apart(edges, marks)


def read():
    source = Path(__file__).resolve().with_name("WildFourthStore.lean").read_text()
    for text in re.findall(r"^  \| \d+ => 0x([0-9a-f]+)$", source, re.M):
        row = int(text, 16)
        for _ in range(16):
            row, word = divmod(row, 2**76)
            if not word:
                continue
            key, value = divmod(word, 2**20)
            group, code = divmod(key, 2**24)
            edges = tuple(code//16**i % 16 for i in range(6))
            marks = []
            while group:
                group, g = divmod(group, 1000)
                assert g
                marks.append((g % 10, g//10 % 10, g//100))
            yield edges, tuple(marks), value
        assert not row


def run():
    totals = [0, 0, 0, 0]
    for edges, marks, value in read():
        all_ways = free(edges, marks)
        assert all_ways*216 == factorial(9)**3
        ok = count(edges, marks)
        assert 0 <= ok <= all_ways and 10**6-ok*10**6//all_ways == value
        totals[len(marks)] += 1
    print("Independent component check by number of groups", *totals[1:])
    assert sum(totals) == 1995


if __name__ == "__main__":
    run()
