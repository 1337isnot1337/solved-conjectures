"""Check the four-term inequality by labelled six-set tests and rooted multiplicities."""

from collections import Counter
from itertools import combinations, permutations
from math import comb

CELLS = dict(zip("abcdefgh", ("03", "05", "14", "15", "23", "24", "25", "25")))
CODES = {437708: 1364233341587, 508407: 10138700306652758,
         508947: 41942155286353, 508867: 564936965278291}
NAMES = "012345abcdefgh"


def edge(i, j):
    return "".join(sorted((i, j)))


def graph(extra):
    E = set("01 02 12 34 35 45 03 14".split()) | set(extra)
    for v in CELLS:
        E.update(edge(i, v) for i in CELLS[v])
    return {i: {j for j in NAMES if edge(i, j) in E} for i in NAMES}


def allowed(G):
    return all(len(G[i] & G[j]) + (j in G[i]) <= 2 for i, j in combinations(G, 2))


def excess(G, S):
    S = set(S)
    k = len(S)
    d = {i: len(G[i] & S) for i in G}
    e = sum(d[i] for i in S) // 2
    r = sum(d[i] for i in "0134")
    value = e + sum(comb(d[i], 2) for i in "012345") + sum(comb(d[i] + 1, 2) for i in CELLS)
    return value + r - k * k + 7 * k - 33


def tests():
    fixed = {"ad", "af"}
    possible = {edge(*p) for p in combinations(CELLS, 2) if allowed(graph(fixed | {edge(*p)}))}
    assert possible == set("ad af bc bg bh ce cg ch dg dh eg eh fg fh".split())
    outcomes = Counter()
    for two in combinations("bc ce cg ch dg dh fg fh".split(), 2):
        G = graph(fixed | set(two))
        if allowed(G):
            best = max(excess(G, S) for S in combinations(CELLS, 6))
            assert best > 0
            outcomes[best] += 1
        else:
            outcomes["quota"] += 1
    assert all(excess(graph(fixed | set(pair.split())), sites) > 0 for pair, sites in [
        ("bc ce", "abcdef"), ("bc dg", "abcdfg"), ("bc fg", "abcdfg"),
        ("cg dh", "acdfgh"), ("dg fh", "abdfgh"), ("dg fg", "abdfgh"),
        ("bc bg", "abcdfg")])
    return outcomes


def marks(code):
    # Lower triangle, with earlier row entries more significant.
    edges = list((j, i) for i in range(11) for j in range(i))
    assert 0 <= code < 1 << len(edges)
    G = [set() for _ in range(11)]
    for k, (i, j) in enumerate(reversed(edges)):
        if code >> k & 1:
            G[i].add(j)
            G[j].add(i)
    triangles = [t for t in combinations(range(11), 3)
                 if all(i in G[j] for i, j in combinations(t, 2))]
    answer = Counter()
    cell = {frozenset(code): v for v, code in CELLS.items() if v != "h"}
    for T, L in permutations(triangles, 2):
        union = set(T) | set(L)
        if len(union) != 6:
            continue
        cross = [(i, j) for i in T for j in L if j in G[i]]
        if len(cross) != 2:
            continue
        for (a, b), (c, d) in permutations(cross):
            order = [a, c, *sorted(set(T) - {a, c}), b, d, *sorted(set(L) - {b, d})]
            labels = {}
            for i in set(range(11)) - union:
                hit = frozenset(str(order.index(j)) for j in G[i] & union)
                if hit in cell:
                    labels[cell[hit]] = i
            if len(labels) != 5:
                continue
            E = {edge(x, y) for x, y in combinations(labels, 2) if labels[x] in G[labels[y]]}
            if not {"ad", "af"} <= E:
                continue
            more = E - {"ad", "af"}
            S = "".join(sorted(labels))
            if S == "abcdf" and more == {"bc"} or S == "acdef" and more == {"ce"}:
                answer["B"] += 1
            if S == "acdfg":
                if not more:
                    answer["A"] += 1
                if more in ({"dg"}, {"fg"}):
                    answer["C"] += 1
                if more == {"cg"}:
                    answer["D"] += 1
    return answer


if __name__ == "__main__":
    print("Pairs of extra edges:", tests())
    for (index, code), name, count in zip(CODES.items(), "ABCD", (1, 2, 1, 1), strict=True):
        assert marks(code) == {name: 2 * count}
        print(index, name, count)
