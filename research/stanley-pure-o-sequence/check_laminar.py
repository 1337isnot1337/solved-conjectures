"""Check laminar.md using face rings over GF(101). Run with python3 -B."""

from collections import Counter
from itertools import combinations_with_replacement as words
from math import comb
from random import Random

from check_flat import P, coefficient, insert, parents, require, subsets


def inverse(matrix):
    n = len(matrix)
    a = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return None
        a[k], a[i] = a[i], a[k]
        a[i] = [x * pow(a[i][i], -1, P) % P for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [(x-a[j][i]*y) % P for x, y in zip(a[j], a[i])]
    return [row[n:] for row in a]


class Node:
    def __init__(self, shape, rng, ids):
        if not shape:
            e = next(ids)
            self.rank, self.leaves, self.parameters = 1, (e,), [{e: 1}]
            self.children, self.variables, self.blocks = [], (), []
            return
        rank, *children = shape
        self.rank = rank
        self.children = [Node(c, rng, ids) for c in children]
        self.leaves = sum((c.leaves for c in self.children), ())
        child_params = [p for c in self.children for p in c.parameters]
        n = len(child_params)
        require(rank < n)
        self.variables = tuple(next(ids) for _ in range(n-rank))
        self.blocks = [self.variables] + [b for c in self.children for b in c.blocks]
        # Check every independent column set to select a representing projection.
        for _ in range(100):
            matrix = [[rng.randrange(P) for _ in range(n)] for _ in range(n)]
            self.back = inverse(matrix)
            if self.back is None:
                continue
            self.parameters = [{e: sum(x*p.get(e, 0) for x, p in zip(row, child_params)) % P
                                for e in self.leaves} for row in matrix[:rank]]
            if all(self.represents(f) for f in subsets(self.leaves, rank)):
                return
        raise ArithmeticError("No projection")

    def represents(self, f):
        rows = {}
        for e in f:
            insert(rows, {j: row[e] for j, row in enumerate(self.parameters)})
        return len(rows) == self.rho(f)

    def rho(self, f):
        if not self.children:
            return int(self.leaves[0] in f)
        return min(self.rank, sum(c.rho(f) for c in self.children))

    def grade(self, m):
        return min(self.rank, sum(i in self.variables for i in m)
                   + sum(c.grade(m) for c in self.children))

    def solve(self, params, image):
        if not self.children:
            image[self.leaves[0]] = params[0]
            return
        lin = params+[{x: 1} for x in self.variables]
        cols = [{x: sum(v*p.get(x, 0) for v, p in zip(row, lin)) % P
                 for x in set().union(*lin)} for row in self.back]
        for c in self.children:
            c.solve(cols[:c.rank], image)
            cols = cols[c.rank:]


def standard(forest, delta, bound):
    image = {}
    for node in forest:
        node.solve([{} for _ in range(node.rank)], image)
    blocks = [b for node in forest for b in node.blocks]
    alphabet = sorted(sum(blocks, ()))
    def key(m):
        return tuple((-sum(x in b for x in m), tuple(m.count(x) for x in b))
                     for b in blocks), m
    rows = {}
    for f in subsets(sorted(image), bound):
        if f in delta or any(p not in delta for p in parents(f)):
            continue
        poly = {(): 1}
        for e in f:
            nxt = Counter()
            for m, a in poly.items():
                for v, b in image[e].items():
                    nxt[tuple(sorted(m+(v,)))] += a*b
            poly = {m: a % P for m, a in nxt.items() if a % P}
        for d in range(bound-len(f)+1):
            for w in words(alphabet, d):
                insert(rows, {key(tuple(sorted(m+w))): a for m, a in poly.items()})
    return {m for d in range(bound+1) for m in words(alphabet, d) if key(m) not in rows}


def check(shape, seed, bound):
    rng = Random(seed)
    tree = Node(shape, rng, iter(range(100)))
    faces = list(subsets(tree.leaves, len(tree.leaves)))
    rank = {f: tree.rho(f) for f in faces}
    cyclic = {f: frozenset(x for x, p in zip(f, parents(f)) if rank[p] == rank[f])
              for f in faces}
    # An arbitrary down-set of cyclic sets gives a complex closed under
    # adding rank-increasing elements. Use both principal and mixed examples.
    cores = sorted(set(cyclic.values()), key=lambda f: tuple(sorted(f)))
    patterns = [[c] for c in cores] + [rng.sample(cores, 2) for _ in range(7)]
    patterns.append(cores)
    seen = {}
    count = 0
    for maximal in patterns:
        delta = frozenset(f for f in faces if any(cyclic[f] <= c for c in maximal))
        if delta in seen:
            continue
        family = standard([tree], delta, bound)
        expected = Counter()
        for f in delta:
            r = rank[f]
            for j in range(tree.rank-r+1):
                for d in range(len(f)+j, bound+1):
                    expected[d, r+j] += ((-1)**j * comb(tree.rank-r, j)
                                         * coefficient(len(f), r, d-j))
        require(Counter((len(m), tree.grade(m)) for m in family) == expected, shape, seed)
        # Independently eliminate the child forest parameters for (5).
        upper = {f: sum(c.rho(f) for c in tree.children) for f in faces}
        plus = set(delta)
        for f in faces:
            if any(p in plus and upper[p] < upper[f] for p in parents(f)):
                plus.add(f)
        child = standard(tree.children, plus, bound)
        for d in range(bound+1):
            for m in words(sorted(sum(tree.blocks, ())), d):
                x = tuple(i for i in m if i not in tree.variables)
                h = len(m)-len(x)+sum(c.grade(x) for c in tree.children)
                if h <= tree.rank:
                    require((m in family) == (x in child), m, shape, seed)
                    count += 1
                if m in family and d < bound and h < tree.rank:
                    raised = tuple(sorted(m+(tree.variables[0],)))
                    require(raised in family and tree.grade(raised) == h+1, m)
        for other, previous in seen.items():
            if other <= delta:
                require(previous <= family)
            if delta <= other:
                require(family <= previous)
        seen[delta] = family
    return len(seen), count


def main():
    line = (2, None, None, None)
    pair = (1, None, None)
    trees = [
        (3, line, line),
        (2, line, pair, None),
        (3, (2, pair, None, None), line),
        (4, (3, line, line), None, None),
    ]
    tests = [check(tree, seed, 5) for tree in trees for seed in (17, 83)]
    print(f"{len(tests)} projections, {sum(t[0] for t in tests)} complex tests, "
          f"{sum(t[1] for t in tests)} cutoff comparisons")


if __name__ == "__main__":
    main()
