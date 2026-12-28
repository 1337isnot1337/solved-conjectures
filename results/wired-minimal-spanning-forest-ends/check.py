#!/usr/bin/env python3
"""Exact test of the inequality in Lemma 1 of PROOF.md on small graphs.

For every n the program compares, with rational numbers,
  P(the component of x in G[q'] has more than n vertices)
with
  sum over W containing x, |W| > n, of (q'/q)^(edges inside W) * P(K_q(x) = W).
On a finite graph D_q is the whole vertex set, so Lemma 1 bounds the first
number by the second. The proof does not depend on this program.
"""
import itertools
import sys
from fractions import Fraction as F


def need(condition):
    """Stop with an error. Unlike assert, this also works under python -O."""
    if not condition:
        raise SystemExit("CHECK FAILED in line %d" % sys._getframe(1).f_lineno)


def component(edges, allowed):
    seen, todo = {0}, [0]
    while todo:
        u = todo.pop()
        for i in allowed:
            if u in edges[i]:
                v = sum(edges[i]) - u
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    return seen


def compare(vertices, edges, q, q2):
    left, right = [F(0)] * (vertices + 1), [F(0)] * (vertices + 1)
    total = F(0)
    for state in itertools.product((0, 1, 2), repeat=len(edges)):
        weight = F(1)
        for s in state:                       # label <= q, in (q, q'], > q'
            weight *= (q, q2 - q, 1 - q2)[s]
        total += weight
        low = component(edges, [i for i, s in enumerate(state) if s == 0])
        high = component(edges, [i for i, s in enumerate(state) if s <= 1])
        inside = sum(a in low and b in low for a, b in edges)
        left[len(high)] += weight
        right[len(low)] += weight * (q2 / q) ** inside
    need(total == 1)
    for n in range(vertices):
        need(sum(left[n + 1:]) <= sum(right[n + 1:]))


if __name__ == "__main__":
    hexagon = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4)]
    k5_minus = [(i, j) for i in range(5) for j in range(i)][:9]
    path = [(i, i + 1) for i in range(6)]
    for name, n, edges in (("hexagon with two chords", 6, hexagon),
                           ("K5 without an edge", 5, k5_minus), ("path", 7, path)):
        for q, q2 in ((F(1, 3), F(2, 5)), (F(1, 2), F(3, 5)), (F(3, 5), F(1))):
            compare(n, edges, q, q2)
        print(name + ": the inequality holds for all tested q, q' and all n")
    print("PASS")
