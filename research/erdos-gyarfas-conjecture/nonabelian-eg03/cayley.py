"""Exact replay for CAYLEY.md. Python 3.12 and SymPy 1.12, assertions enabled."""

from collections import defaultdict, deque
from functools import cache
from itertools import combinations
from math import gcd

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

from solvable import ladder_cases


def basis(rows):
    """Integral row span, in a canonical basis."""
    return tuple(tuple(map(int, row)) for row in hermite_normal_form(Matrix(rows).T).T.tolist())


def chords(graph):
    seen = {0}
    todo = deque([0])
    tree = set()
    while todo:
        u = todo.popleft()
        for v in graph[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
                tree.add((u, v))
                tree.add((v, u))
    assert len(seen) == len(graph)
    number = {}
    for u, neighbors in enumerate(graph):
        assert len(set(neighbors)) == 3 and u not in neighbors
        for v in neighbors:
            assert u in graph[v]
            if (u, v) not in tree and (v, u) not in number:
                number[u, v] = len(number)
    return number


def cover_test(graph, direct, words, exceptions=()):
    """Check every branch of the collision argument over integral lattices."""
    number = chords(graph)
    rank = len(number)
    full = tuple(tuple(int(i == j) for i in range(rank)) for j in range(rank))

    @cache
    def trace(root, word):
        at = root
        counts = [0] * rank
        for step in word:
            end = graph[at]['abc'.index(step)]
            if (at, end) in number:
                counts[number[at, end]] += 1
            if (end, at) in number:
                counts[number[end, at]] -= 1
            at = end
        return at, tuple(counts)

    def difference(root, s, t):
        u, x = trace(root, s)
        v, y = trace(root, t)
        assert u == v
        return tuple(a-b for a, b in zip(x, y))

    @cache
    def orbit(s, t):
        return basis([difference(root, s, t) for root in range(len(graph))])

    assert len(direct) in (4, 8, 16, 32)
    assert trace(0, direct)[0] == 0
    assert len({trace(0, direct[:i])[0] for i in range(len(direct))}) == len(direct)

    queue = deque([()])
    proved = {full}
    used = []
    while queue:
        h = queue.popleft()
        if h in proved:
            continue
        if h in exceptions:
            proved.add(h)
            continue
        W = words(h, len(used))
        used.append(W)
        assert len(W) == 3 and len({len(w) for w in W}) == 1 and len(W[0]) in (2, 4, 8, 16, 32)
        # Endpoint differences must vanish using only the previous relations.
        assert basis(h + tuple(difference(0, W[0], w) for w in W)) == h
        fibers = defaultdict(list)
        for w in W:
            for i in range(1, len(w)):
                prefix = w[:i]
                fibers[trace(0, prefix)[0]].append(prefix)
        fibers[0].append('')
        fibers[trace(0, W[0])[0]].append(W[0])
        assert sum(map(len, fibers.values())) == 3*len(W[0])-1
        rows = {orbit(s, t) for f in fibers.values() for s, t in combinations(f, 2)}
        children = {basis(h + row) for row in rows}
        assert h not in children
        queue.extend(sorted(children))
        proved.add(h)
    return used


def toggles(values, alternating):
    n = len(values)
    rows = []
    for sheet in range(1 << max(values).bit_length()):
        for j, value in enumerate(values):
            delta = -1 if alternating and j % 2 else 1
            rows.append((n*sheet + (j+delta) % n, n*sheet + (j-delta) % n,
                         n*(sheet ^ value) + j))
    return rows


def check_lamps():
    # Letters x are involutions indexed by a slot. The other steps stay in a row.
    for lamps, start, words in [
        ([1, 2, 4, 8], 1, ('+x-x-x+++x--x-x+', '-x++x+x-x--x++x-', 'x-x+++x---x++x-x')),
        ([1, 2, 2, 4, 4, 8], 1, ('+x+x-x+x++x---x-', '-x+++++x-----x+x', 'x-x+++++x-----x+')),
        ([1, 2, 4, 1, 8], 1, ('+x-x-x+x+x+x+x--', '-x+x+x+x+x--x-x+', 'x++x+x--x-x-x++x')),
    ]:
        points = [(start, 0)]
        ends = []
        for w in words:
            assert len(w) == 16
            i, x = points[0]
            for c in w:
                if c == 'x':
                    x ^= lamps[i]
                else:
                    assert c in '+-'
                    i += 1 if c == '+' else -1
                    assert 0 <= i < len(lamps)
                points.append((i, x))
            ends.append(points.pop())
        assert len(set(ends)) == 1 and len(set(points + ends)) == 47


def check_half_turns():
    u, v = (1, 0), (0, 1)
    for jumps, words in [
        ([u, u, v, v], ('++++++x-', '-x++++++', 'x++x+++x')),
        ([u, u, v, v, (-1, 1), (-1, 1)],
         ('+x+x-x-x-x-x-x+x', '-x-x-x+x-x--x+++', 'x-x--x+++++x----')),
        ([(1,), (1,), (-1,), (-1,), (1,), (1,)], ('+x+x+x++', '-------x', 'x-------')),
    ]:
        n = len(jumps)
        m = len(words[0])
        points = [(0, (0,) * len(jumps[0]))]
        ends = []
        for w in words:
            assert m in (8, 16) and len(w) == m
            i, x = points[0]
            for c in w:
                if c == 'x':
                    sign = 1 if i < n else -1
                    x = tuple(a + sign*b for a, b in zip(x, jumps[i % n]))
                    i = (i + n) % (2*n)
                else:
                    assert c in '+-'
                    i = (i + (1 if c == '+' else -1)) % (2*n)
                points.append((i, x))
            ends.append(points.pop())
        assert len(set(ends)) == 1
        points.append(ends[0])
        assert len(points) == 3*m-1
        for (i, x), (j, y) in combinations(points, 2):
            if i == j:
                assert gcd(*(a-b for a, b in zip(x, y))) in {1, 2}


def check_rows(graph, direct, rows, exceptions=()):
    used = cover_test(graph, direct, lambda h, k: rows[k].split(), exceptions)
    assert len(used) == len(rows)
    print(f'{len(graph)} vertices, base word {direct}, {len(used)} relation lattices checked')


def check_iii():
    ladder_cases()
    check_lamps()
    check_half_turns()
    check_rows(toggles([1, 1, 2, 2, 3, 3], True), 'acac', PAIRS)
    check_rows(toggles([1, 2, 3] * 2, True), 'abacabac', TRIPLES)
    print('Three involutions: finite checks passed')


PAIRS = """
cababababcacabac bacbcbababcabcab acbabababcacabca
cbabcbab babcbabc abacabca
cababacabcbcbacb bacbacabcbcbabca ababacabcbcbacbc
cabababacabcbabc bacabcbcbcbacbca abcbabcbcbababcb
cababababababcba bacababababababc ababababcacacacb
cabababacababcbc babcbcabababcaca acacbabcbcababab
cababababcababca bacabcbcbabacabc acbababacababacb
cababacababacbca bacacbcbcbcababc acabcbcbcbcacbab
cbacacbc babcacba abcacbab
cababababacbcbcb babcbcbcbacbcbca abacbcbcbacbcbac
cabababababababa bababababacbcbac abcbacbabacbabab
cabababababababc bababababacbacab abcbabababacbaba
cabababacabacaba bacababacbababcb abcbcbabcbcbabac
cababacababcbcbc bacbacabacbcbcba abacabcbacbcbacb
cabababa babcacbc abcbcbcb
cabababababababa bababacabcbababc abcacbacbacabacb
cabababc babcacba ababcacb
cabababababacaba babcacabcbabacab abacacacbacbcabc
cababacababacaba babacbacacabacbc acabcacabacabacb
cababaca bcbacbab acbcacbc
cababacababacabc bacbacacbcacabca acabcbcabcbcacab
cababcab bcababca acacbcbc
cababacb bcababca ababcabc
cababacb bacbabca ababacbc
cababacb bacabaca ababcabc
cabababc babcacba ababcacb
cabababababacaba babcababacabacbc abcbcbcabacbcacb
cababacababacbab babcbabcbcbcbabc abcbcbabcbabcbca
cababaca bcbcabab acbcacbc
cababcab bcababca ababcabc
cababaca bcbcabab acbcacbc
""".splitlines()[1:]
TRIPLES = """
cababacacbacbcac babacbcbabacacab abcbcbabacacbaba
cababababababcab bacacbabababacbc acacbcbacacbcaba
cabcabcb bcbacbac acacabca
cabababababacbcb bcbabcabababcaba acbacbabcababcac
cababababababcba bacababababababc abacbabcbcbabcab
cababababababcba bacababababababc abacacabababcacb
cababacababacbca bacbabacbcbcbcac acacbcbcbcbacbab
cabcabcb bcbacbac acacabca
cababacababacaba babacabacabcacac acababcabacbcacb
cabababababacaba babacabcbabacacb ababacabcbacabac
cabababc bacbabca abcabacb
cabababababacaba babababacabcacbc abacabcababacbcb
cababaca bcbabacb acbcacbc
cabababc bacbabca abcabacb
cabababababacaba babacabacbcbabac abababacabcbcacb
cabababa bacabcac abcacacb
cababacababacabc bacabcabcacacbcb acbacbacbcbcacba
cababacababacabc bacbcacabacacbca acacabcabacbcacb
cababacababacaba babacabacabcacac acababcabacbcacb
cababaca babacacb acacbcac
cababacb bcababac abacacba
cabababa bacabcac abcacacb
cabababc bacabaca abcbabcb
cabababc bacbabca abcabacb
cababaca babcacab acbcacbc
""".splitlines()[1:]


if __name__ == "__main__":
    check_iii()
