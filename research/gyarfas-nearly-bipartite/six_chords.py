"""Check the conditional six-chord obstruction in six-chords.md."""
from itertools import combinations, product
from collections import Counter, defaultdict

def check(E, B):
    N = defaultdict(list)
    for a, b, c in E:
        if a == b:
            return
        N[a].append([b, c])
        N[b].append([a, c])
    D = {}
    for i in B:
        for u, c in N[i]:
            v = i
            while u not in B:
                if len(N[u]) != 2:
                    return
                (a, r), (b, t) = N[u]
                if v == a:
                    v, u, c = (u, b, c ^ t)
                else:
                    v, u, c = (u, a, c ^ r)
            if i < u:
                D[i, u] = 1 ^ c
    if len(D) != 6:
        return
    for t in product(range(2), repeat=3):
        r = dict(zip(B, (0,) + t))
        if all((r[i] ^ r[j] == D[i, j] for i, j in D)):
            return tuple(((i, r[i]) for i in B))

def patterns(k=6, taps=range(12)):
    n = k * 2
    for nt in (0, 2, 3):
        for T in combinations(taps, nt):
            for m in range(1, k + 1):
                if 2 * m + nt < 4 - (nt == 3):
                    continue
                for ports in combinations(range(k), m):
                    R = sorted([x for i in ports for x in (2 * i, 2 * i + n)] + [i * 2 + 1 for i in T])
                    E = [(2 * i, 2 * i + n, 1) for i in ports]
                    if nt == 2:
                        E += [(2 * T[0] + 1, 2 * T[1] + 1, 0)]
                    if nt == 3:
                        E += [(i * 2 + 1, -1, 0) for i in T]
                    for b in combinations(R, 4 - (nt == 3)):
                        B = b + ((-1,) if nt == 3 else ())
                        zz = [i for i in R if i not in B]
                        for z in [zz, zz[1:] + zz[:1]][:1 + (len(zz) > 0)]:
                            miss = [(x, y) for x, y in zip(z[::2], z[1::2])]
                            if any((R[(R.index(a) + 1) % len(R)] != b for a, b in miss)):
                                continue
                            M = E + [(a, b, 0) for a, b in zip(R, R[1:] + R[:1]) if (a, b) not in miss]
                            t = check(M, B)
                            if t:
                                yield (t, T)

def cnf(k=6, taps=range(12)):
    from pysat.solvers import Solver
    from pysat.formula import IDPool
    p = IDPool()
    v = p.id
    s = Solver()
    num = Counter()
    for t, T in patterns(k, taps):
        num[len(T)] += 1
        cl = [(-1) ** b * v(i if i != -1 else T) for i, b in t]
        s.add_clause(cl)
        s.add_clause([-j for j in cl])
    print('num', num, 'sat', s.solve(), flush=True)
    n = k * 2
    models = []
    while s.solve():
        m = s.get_model()
        w = [int(v(i) in m) for i in range(0, n * 2, 2)]
        a = [int(v(i * 2 + 1) in m) for i in taps]
        models.append((''.join(map(str, w)), ''.join(map(str, a))))
        s.add_clause([v(i) * (-1) ** b for i, b in zip(range(0, n * 2, 2), w)])
    print('distinct colors', len(models), 'samples', models[:7])
    expected = {('1' * a + '0' * (12 - a)) * 2 for a in range(4, 9)}
    words = {w[i:i + 12] for w in expected for i in range(12)}
    assert {w for w, _ in models} == words and len(models) == 60
    assert num == {0: 15, 2: 4572, 3: 33512}
if __name__ == '__main__':
    cnf()
