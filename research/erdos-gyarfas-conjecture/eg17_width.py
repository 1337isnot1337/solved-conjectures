"""Finite self-checks for EG17-WIDTH.md. Run without -O with NetworkX 3.7."""

import itertools as it
import random
from collections import Counter, defaultdict

import networkx as nx


def paths(adj, root):
    # All simple path vertex sets by end, including the starting vertex.
    pairs = defaultdict(set)

    def visit(x, m):
        pairs[x].add(m)
        for y in adj[x]:
            if m >> y & 1 == 0:
                visit(y, m | 1 << y)

    visit(root, 1 << root)
    return pairs


def has_base(arms):
    # Starts already removed, so the remaining masks must be disjoint.
    if not arms:
        return True
    if any(not a for a in arms):
        return False
    arms = sorted(arms, key=len)
    for m in arms[0]:
        if has_base([[s for s in cand if not s & m] for cand in arms[1:]]):
            return True
    return False


def check_cell(H, apex, c):
    ordinary = set(H) - {apex}
    # Multiple outside neighbours may be represented by a single apex.
    if any(H.degree(v) < 3 for v in ordinary if apex not in H[v]):
        return
    if not nx.is_biconnected(H):
        return
    if len(ordinary) < 5:
        return
    c["admissible"] += 1
    pp = {v: paths(H, v) for v in H}
    delta = set()
    for u, v in it.combinations(sorted(ordinary), 2):
        lengths = {
            m.bit_count() - 1 for m in pp[u][v] if apex < 0 or m >> apex & 1 == 0
        }
        if any(i + 1 in lengths or i + 2 in lengths for i in lengths):
            delta.add((u, v))
    for x, y in it.permutations(ordinary, 2):
        if y not in H[x]:
            continue
        S = ordinary - {x, y}
        for T in it.combinations(sorted(S), 3):

            def arms(starts, ends):
                forbidden = set(ends) | set(starts)
                return [
                    [
                        m ^ (1 << s)
                        for m in pp[s][e]
                        if all(m >> w & 1 == 0 for w in forbidden - {s, e})
                        and (apex < 0 or e == apex or not m >> apex & 1)
                    ]
                    for s, e in zip(starts, ends)
                ]

            if not any(
                has_base(arms((x, x, y), P))
                for P in ((T[0], T[1], T[2]), (T[0], T[2], T[1]), (T[1], T[2], T[0]))
            ):
                continue
            c["Y"] += 1
            if any((u, v) in delta for u, v in it.combinations(T, 2)):
                c["adjustable"] += 1
                continue
            assert apex >= 0, (H.edges, T, x, y)
            allends = (*T, apex)
            ok = False
            for pair in it.combinations(allends, 2):
                sequence = pair + tuple(v for v in allends if v not in pair)
                if has_base(arms((x, x, y, y), sequence)):
                    ok = True
                    break
            assert ok, (H.edges, apex, x, y, T)
            c["needed_fan"] += 1


def check_chain(rng, B, style, totals):
    P = 1 << (131072 * B * B - 1).bit_length()
    # Each pending key stores the first of a pair of odd-index steps.
    pending = {}
    refs = []
    cumulative = [0]
    pairset = []
    # Star closing paths, with one independent spoke per junction.
    rad = [rng.randrange(1, 4 * B + 1)]
    ends = [0]
    j = 0
    while cumulative[-1] < 2 * (P - 100 * B):
        j += 1
        rad.append(rng.randrange(1, 4 * B + 1))
        if j % 2 == 0:
            value = rng.choice([(B + 1) // 2, 64 * B, rng.randint(B, 64 * B)])
        else:
            q = (
                rng.randrange(3)
                if style == "mixed"
                else {"diamond": 0, "ones": 1, "twos": 2}[style]
            )
            if q == 0:
                a, b, c, d = (rng.randint(1, 31 * B) for _ in range(4))
                menu = a + c, b + d, a + 1 + d, b + 1 + c
                key = d - c
                if key in pending:
                    i, m = pending.pop(key)
                    pairset.append((i, j, m[2] - m[0], menu[3] - menu[1]))
                    value = menu[1]
                else:
                    pending[key] = (j, menu)
                    value = menu[0]
            else:
                value = rng.randint(B, 64 * B - 2)
                if q == 2:
                    pairset.append((j, j, 2, 0))
                elif "one" in pending:
                    pairset.append((pending.pop("one"), j, 1, 1))
                else:
                    pending["one"] = j
        assert 1 <= value <= 64 * B
        refs.append(value)
        cumulative.append(cumulative[-1] + value)
        if cumulative[-1] >= len(ends) * (P - 100 * B):
            ends.append(j)
    assert len(ends) == 3 and j <= 10**7 * B
    assert all(s + t == 2 for i, j, s, t in pairset)
    for u in range(3):
        for v in range(u + 1, 3):
            a, b = ends[u], ends[v]
            if (cumulative[b] + rad[b] - cumulative[a] - rad[a]) % 2:
                continue
            baseline = sum(refs[a:b]) + rad[a] + rad[b]
            delta = (v - u) * P - baseline
            assert 28 * B <= delta <= 264 * B and not delta % 2
            assert b - a >= 2045 * B
            switches = [z for z in pairset if a < z[0] and z[1] <= b]
            assert len(switches) >= 300 * B
            use = switches[: delta // 2]
            changes = {q for i, j, x, y in use for q in (i, j)}
            assert len(changes) == sum(1 + (i != j) for i, j, x, y in use)
            total = baseline + sum(x + y for i, j, x, y in use)
            assert total > 2 and total & (total - 1) == 0
            totals["filled"] += 1
            totals["steps"] += len(refs)
            totals["largest_B"] = max(B, totals["largest_B"])
            return
    raise AssertionError


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These checks require assertions.")
    cells = Counter()
    for graph in nx.graph_atlas_g():
        if len(graph) >= 5:
            for apex in [-1, *graph]:
                check_cell(graph, apex, cells)
    print(nx.__version__, cells, flush=True)

    rng = random.Random(29617)
    chains = Counter()
    for scale in [2, 3, 5, 11, 22, 37]:
        for style in ["diamond", "ones", "twos", "mixed"]:
            for _ in range(3):
                check_chain(rng, scale, style, chains)
    print(chains)
