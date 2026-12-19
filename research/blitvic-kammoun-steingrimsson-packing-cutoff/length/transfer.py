"""Direct comparison of seam walks with literal packing posets."""
from collections import Counter
from functools import cache
from itertools import groupby
from math import prod

from check import count, patterns


def runs(pattern, stride):
    k = len(pattern)
    p, s = set(pattern[:-stride]), set(pattern[stride:])
    parts = []
    begin = diff = 0
    for r in range(k):
        diff += (r in p) - (r in s)
        if diff == 0:
            if r == begin:
                assert r not in p and r not in s
                return None
            code = tuple((int(i in p), int(i in s)) for i in range(begin, r+1))
            direction = code[0][0] - code[0][1]
            assert direction in (-1, 1)
            parts.append((direction, code))
            begin = r+1
    assert begin == k
    result = []
    for sign, group in groupby(parts, key=lambda u: u[0]):
        result.append(tuple(t if sign == 1 else tuple((b, a) for a, b in t)
                            for _, t in group))
    return tuple(result)


BEGIN = (False, (), True)
END = (True, (), False)


@cache
def machine(code):
    k = len(code)
    a, b = [0], [0]
    for p, s in code:
        a.append(a[-1]+p)
        b.append(b[-1]+s)
    assert a[-1] == b[-1] > 0 and all(a[t] > b[t] for t in range(1, k))

    def compatible(u, active, v):
        t = ((k,) if u else ()) + active + ((0,) if v else ())
        return all(b[x] == a[y] for x, y in zip(t, t[1:]))

    def moves(u, active, v):
        for start in range(1+v):
            before = active + (0,)*start
            n = len(before)
            for lo in range(n):
                for hi in range(lo+1, n+1):
                    if start and hi != n:
                        continue
                    after = tuple(x+(lo <= i < hi) for i, x in enumerate(before))
                    if any(not (code[before[i]][1] and code[before[i+1]][0]
                                and b[after[i]] == a[after[i+1]])
                           for i in range(lo, hi-1)):
                        continue
                    finish = int(after[0] == k)
                    for more in ((False, True) if start else (v,)):
                        if not compatible(u, after, more):
                            continue
                        assert after.count(k) == finish
                        state = (bool(u or finish), after[finish:], more)
                        yield state, start, finish

    todo = [BEGIN]
    edges = {}
    for x in todo:
        edges[x] = list(moves(*x))
        for y, _, _ in edges[x]:
            if y not in todo:
                todo.append(y)
    assert END in todo and not edges[END]
    assert len(edges) <= 4 * 2 ** (k-1)
    return edges


@cache
def tally(run, j):
    machines = tuple(map(machine, run))
    n = len(run)

    @cache
    def completions(states, started, balances):
        if states == (END,)*n:
            return int(started == j and not any(balances))
        total = 0
        for i, state in enumerate(states):
            for step, start, finish in machines[i][state]:
                if start and (started == j if i == 0 else not balances[i-1]):
                    continue
                nxt = list(balances)
                if i:
                    nxt[i-1] -= start
                if i+1 < n:
                    nxt[i] += finish
                total += completions(states[:i]+(step,)+states[i+1:],
                                     started+(i == 0 and start), tuple(nxt))
        return total

    ans = completions((BEGIN,)*n, 0, (0,)*(n-1))
    completions.cache_clear()
    return ans


if __name__ == '__main__':
    cases = Counter()
    for k in range(2, 10):
        for d in range(1, k):
            for pattern in patterns(k, d):
                parts = runs(pattern, d)
                if not parts:
                    continue
                cases[max(map(len, parts))] += 1
                for j in range(1, 5):
                    got = prod(tally(part, j) for part in parts)
                    actual = count(pattern, d, j)
                    assert got == actual, (pattern, d, j, parts, got, actual)
    print('diagrams by longest run', sorted(cases.items()), 'total', sum(cases.values()))
    print('elementary machines', machine.cache_info().currsize)
