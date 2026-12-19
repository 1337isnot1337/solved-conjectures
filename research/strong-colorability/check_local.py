"""Exhaustive small checks for the layered updates and weight reversal."""

from itertools import combinations, product


def independent(T, N):
    return all(not (N[x] & T) for x in T)


def test(N, part, h):
    V = set(N)

    def pit(T):
        return len({part[x] for x in T}) == len(T) and independent(T, N)

    def leaves(T, X):
        return {y: i for x, i in X.items() for y in N[x] & T}

    def valid(T, X):
        if not pit(T) or T & X.keys() or not independent(X.keys(), N):
            return False
        Y = leaves(T, X)
        if sum(len(N[x] & T) for x in X) != len(Y):
            return False
        return all(all(Y.get(y, h + 1) < i for y in T if part[y] == part[x])
                   for x, i in X.items())

    def prune(T, X):
        kept = {}
        for x, i in sorted(X.items(), key=lambda p: p[1]):
            Y = leaves(T, kept)
            if all(Y.get(y, h + 1) < i for y in T if part[y] == part[x]):
                kept[x] = i
        return kept

    def value(T, X):
        Y = leaves(T, X)
        return [len(T)] + [a for j in range(1, h + 1) for a in
                           (list(X.values()).count(j), -list(Y.values()).count(j))]

    def moves(T, X):
        Y = leaves(T, X)
        for x in V:
            for i in range(1, h + 1):
                if X.get(x, h + 1) <= i:
                    continue
                if any(Y.get(y, h + 1) >= i for y in T if part[x] == part[y]):
                    continue
                if any(min(X.get(y, h + 1), Y.get(y, h + 1)) <= i for y in N[x]):
                    continue
                W = {z: j for z, j in X.items()
                     if z != x and z not in N[x] and not (N[z] & N[x] & T)}
                W[x] = i
                yield T, prune(T, W)
            if x in X and not N[x] & T:
                S = {y for y in T if part[y] != part[x]} | {x}
                yield S, prune(S, {z: j for z, j in X.items() if part[z] != part[x]})

    def subsets():
        for k in range(len(V) + 1):
            for items in combinations(V, k):
                yield set(items)

    pits = [T for T in subsets() if pit(T)]
    counts = [0, 0, 0]
    for T in pits:
        for labels in product(range(h + 1), repeat=len(V - T)):
            X = {x: i for x, i in zip(sorted(V - T), labels) if i}
            if not valid(T, X):
                continue
            counts[0] += 1
            for S, W in moves(T, X):
                assert valid(S, W)
                assert value(T, X) < value(S, W)
                counts[1] += 1
            if not X:
                continue
            Y = set(leaves(T, X))
            Z = set(X) | Y
            f = {x: len(N[x] & Z) for x in V}
            good = {y for y in Y if all(f[x] for x in V if part[x] == part[y])}
            if not good:
                continue
            for I in pits:
                for _ in range(len(Y) + 1):
                    free = {y for y in good - I if not (N[y] & I)}
                    assert sum(f[x] for x in I) >= len(good) - len(free)
                    counts[2] += 1
                    if not free:
                        break
                    used = {part[y] for y in free}
                    I = {x for x in I if part[x] not in used} | free
                    assert pit(I)
    return counts


def main():
    # All labelled graphs on three pairs, with intrapart edges discarded.
    part = [i // 2 for i in range(6)]
    pairs = [(x, y) for x, y in combinations(range(6), 2) if part[x] != part[y]]
    total = [0, 0, 0]
    graphs = 0
    # Canonical representatives under the eight independent flips.
    for bits in product((0, 1), repeat=len(pairs)):
        E = {pair for pair, bit in zip(pairs, bits) if bit}
        if any(sorted((x ^ flip[part[x]], y ^ flip[part[y]]) for x, y in E) < sorted(E)
               for flip in product((0, 1), repeat=3)):
            continue
        N = {x: set() for x in range(len(part))}
        for x, y in E:
            N[x].add(y)
            N[y].add(x)
        stats = test(N, part, 2)
        total = [a + b for a, b in zip(total, stats)]
        graphs += 1
    print(graphs, "graphs,", total[0], "states,", total[1], "updates,",
          total[2], "incidence tests")


if __name__ == "__main__":
    main()
