#!/usr/bin/env python3
"""Check branch replacement and the two-copy test by direct exact covers."""
from itertools import combinations
from random import Random

from verify_pendant_probes import augment, profiles, wedge
from verify_treewidth_dp import direct


def connected_from_root(n, edges):
    seen = {0}
    while True:
        new = seen | {v if u in seen else u for u, v in edges
                      if u in seen or v in seen}
        if new == seen:
            return len(new) == n
        seen = new


def rooted_stock(rng):
    stock = []
    for n in range(2, 6):
        possible = list(combinations(range(n), 2))
        masks = list(range(1 << len(possible)))
        rng.shuffle(masks)
        accepted = 0
        for mask in masks:
            edges = tuple(e for i, e in enumerate(possible) if mask & (1 << i))
            if len(edges) <= 6 and connected_from_root(n, edges):
                d = sum(0 in e for e in edges)
                q = min(p - (d + ends[0]) // 2 for p, ends in profiles(n, edges))
                assert direct(augment(n, edges, (d,) + (0,) * (n - 1)))[0] == d + q
                stock.append((n, edges, d, q))
                accepted += 1
                if accepted >= 80:
                    break
    return stock


def make_union(branches):
    out = []
    next_vertex = 1
    for n, edges, _, _ in branches:
        names = (0,) + tuple(range(next_vertex, next_vertex + n - 1))
        out.extend((names[u], names[v]) for u, v in edges)
        next_vertex += n - 1
    return out


def main():
    rng = Random(58342)
    stock = rooted_stock(rng)
    two_copy_count = 0
    for n, edges, d, q in stock:
        two = wedge(n, edges, 0, 2)
        two.append((0, 2 * n - 1))
        assert direct(two)[0] == d + 2 * q + 1
        two_copy_count += 1

    balanced = dominant = bridges = 0
    for _ in range(1500):
        branches = rng.choices(stock, k=rng.randrange(2, 6))
        while sum(len(h[1]) for h in branches) > 13:
            branches = rng.choices(stock, k=rng.randrange(2, 6))
        # Ensure the test covers highly skewed root degrees as well.
        if _ % 4 == 0:
            branches = [rng.choice([h for h in stock if h[2] >= 3]), stock[0]]
        n_a, edges_a, _, _ = branches[0]
        n_b, edges_b, _, _ = branches[1]
        joined = list(edges_a) + [(u + n_a, v + n_a) for u, v in edges_b]
        joined.append((0, n_a))
        one_a = (1,) + (0,) * (n_a - 1)
        one_b = (1,) + (0,) * (n_b - 1)
        assert direct(joined)[0] == (direct(augment(n_a, edges_a, one_a))[0]
                                     + direct(augment(n_b, edges_b, one_b))[0] - 1)
        bridges += 1
        D = sum(h[2] for h in branches)
        expected = direct(make_union(branches))[0]
        cap = (D + 1) // 2
        for j, (n, edges, d, q) in enumerate(branches):
            if all(i == j or h[2] <= cap for i, h in enumerate(branches)):
                leaves = (D - d,) + (0,) * (n - 1)
                rebuilt = direct(augment(n, edges, leaves))[0]
                assert rebuilt + sum(h[3] for i, h in enumerate(branches) if i != j) == expected
        if all(h[2] <= cap for h in branches):
            balanced += 1
            assert expected == cap + sum(h[3] for h in branches)
        else:
            dominant += 1
    print(f"{two_copy_count} two-copy-plus-leaf fixtures; "
          f"{balanced} balanced and {dominant} degree-dominant replacements; "
          f"{bridges} bridge identities passed")


if __name__ == "__main__":
    main()
