"""Check physical mixed sites, forest corrections, and the four-direction sampling bound."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import ceil, comb, log

from verify_nonlinear_puncture_superposition import MARKED, divergence, forest_correction, forest_order
from verify_paired_puncture_flows import flows


def check_physical_graph():
    n = 6
    edges = tuple(combinations(range(n), 2))
    full = (1 << len(edges)) - 1
    private = defaultdict(list)
    complete = []
    for row, mask in flows(n, edges):
        if mask == full:
            complete.append(row)
        elif (full ^ mask).bit_count() == 1 and next(x for x in row if x) == 1:
            private[(full ^ mask).bit_length()-1].append(row)
    totals = Counter()
    outcome = {}
    for e, g in combinations(range(len(edges)), 2):
        f, j = private[e][0], private[g][0]
        red = {i for i, (a, b) in enumerate(zip(f, j)) if a == b}
        centers = defaultdict(list)
        for w in range(n):
            if w in edges[e] or w in edges[g]:
                continue
            site = {i for i, edge in enumerate(edges) if w in edge}
            classes = sorted((site & red, site - red), key=len)
            if not classes[0]:
                continue
            thin, thick = classes
            assert len(thin) == 2 and len(thick) == 3
            minorities = set()
            for flow in (f, j):
                inc = {i: flow[i] * (1 if edges[i][0] == w else -1) % 3 for i in site}
                cnt = Counter(inc.values())
                minorities.add(next(i for i in site if cnt[inc[i]] == 1))
            assert minorities == thin
            for t in thin:
                centers[t].append((w, thin, thick))
        for t, tests in centers.items():
            marks = {e, g, t}
            mask = sum(1 << i for i in marks)
            order = forest_order(n, edges, mask)
            assert order is not None
            for h in private[t]:
                columns = list(zip(f, j, h))
                raw = tuple(x*y*z % 3 for x, y, z in columns)
                alpha = divergence(n, edges, raw)
                for w, thin, thick in tests:
                    residual = sum(h[i] * (1 if edges[i][0] == w else -1) for i in thin) % 3
                    assert residual and alpha[w]
                    assert {f[i]*h[i] % 3 for i in thick} == {1, 2}
                    totals["forced_crossings"] += 1
                classes = defaultdict(list)
                for i, column in enumerate(columns):
                    if i not in marks:
                        classes[tuple(x*column[0] % 3 for x in column)].append(i)
                if len(classes) < 4:
                    continue
                totals["four_direction_triples"] += 1
                y = forest_correction(n, edges, raw, order)
                if y is None:
                    totals["forest_failure"] += 1
                    continue
                totals["compatible_forest"] += 1
                assert y[t]
                corrected = tuple((a+b) % 3 for a, b in zip(raw, y))
                assert not any(divergence(n, edges, corrected))
                # A common odd rule has one signed output per projective input direction.
                key = tuple(tuple((i, f[i]) for i in indices) for indices in classes.values())
                if key not in outcome:
                    outcome[key] = any(all(len({row[i]*s % 3 for i, s in group}) == 1
                                           for group in key) for row in complete)
                if outcome[key]:
                    totals["full_rule"] += 1
                    continue
                degrees = Counter(label for i in marks for label in MARKED[columns[i]])
                shape = "star" if 3 in degrees.values() else "triangle"
                zeros = {i for i, x in enumerate(corrected) if not x}
                assert zeros == {e, g} if shape == "star" else zeros in ({e}, {g})
                totals[shape] += 1
    assert all(totals[k] for k in ("forced_crossings", "four_direction_triples", "compatible_forest",
                                  "full_rule", "forest_failure"))
    print("K6 physical tests:", dict(totals))


def check_window():
    for length in range(1, 9):
        # For a fixed reference sign word, division by it permutes the four-letter outcomes.
        failing = sum(len(set(word)) < 4 for word in product(range(4), repeat=length))
        exact = sum((-1)**(j+1)*comb(4, j)*(4-j)**length for j in range(1, 5))
        assert failing == exact <= 4*3**length
    for n in [8192, 8194, 10000, 100000, 1000000]:
        m = 5*n//2
        window = 1+ceil(log(8*m)/log(4/3))
        assert window <= n/100 <= (n/2+18)/15
        assert (n-6)/33-window-2 >= n/50
    print("Exact sign windows of lengths one through eight and the stated thresholds pass.")


if __name__ == "__main__":
    check_physical_graph()
    check_window()
