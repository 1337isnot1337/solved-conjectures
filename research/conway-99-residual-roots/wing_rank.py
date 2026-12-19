"""Exact checks for two triangles meeting at one point. Python 3.12 and C++20."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import os
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from edge_rank import labels


SITES = range(12)
Y0 = (-2, -1, -1, 0, 1, 1, 2, 0, -1, -3, 1, 3)
Z0 = (1, -1, -3, 1, 3, 2, -1, -2, 0, -1, 0, 1)
MARK = (0, 4, 1, 5)


def orbit():
    """Relabelings of the exceptional pair of cycles, allowing both swaps."""
    M, N, _ = labels((4, 2))
    for swap, rev, i, j in product(range(2), range(2), range(8), range(4)):
        sign = -1 if rev else 1
        a, b, c, d = MARK
        y, z, m, n = Y0, Z0, M, N
        if swap:
            a, b, c, d = c, d, a, b
            y, z, m, n = z, y, n, m
        if rev:
            a, b, c, d = b, a, d, c
        perm = []
        for t, length, start in ((i, 8, 0), (j, 4, 8)):
            step = -1 if (t+swap)%2 else 1
            perm.extend(start+(t+step*k)%length for k in range(length))
        w = [0]*24
        for v, index in enumerate(perm):
            assert perm[m[v]] == M[index] and perm[n[v]] == N[index]
            w[index], w[index+12] = sign*y[v]%7, sign*z[v]%7
        yield (perm[a], perm[b], perm[c], perm[d]), tuple(w)


def row_possible(y, z, M, N, a, b, c, d, beta, h):
    for i in SITES:
        l = 2 - (a, b, M[a], c).count(i)
        m = 2 - (b, a, M[b], d).count(i)
        if min(l, m) < 0:
            return False
        both = (3-beta)*(i == a)+(3*beta-1)*(i == b)
        freq = Counter(z+z)
        freq.subtract([z[i], z[M[i]], z[N[i]], (both-y[i])%7])
        if min(freq.values()) < 0:
            return False
        req = Counter((-6*h-y[i]-y[j])%7 for j in SITES if j not in (i, M[i]))
        for total, count in req.items():
            cap = 0
            for r in range(7):
                s = (total-r)%7
                if r == s:
                    cap += freq[r]//2
                if r < s:
                    cap += min(freq[r], freq[s])
            if cap < count-l-m:
                return False
    return True


def classify(lines):
    seen = Counter()
    exceptions = set()
    for line in lines:
        p, k, *r, values = line.split()
        beta = int(k)
        M, N, _ = labels(tuple(map(int, p)))
        a, b, c, d = marks = tuple(map(int, r))
        w = tuple(map(int, values))
        y, z = w[:12], w[12:]
        h = -3*(1+beta)%7
        seen['words'] += 1
        for i in SITES:
            assert (3*y[i]-y[M[i]]-z[i]-(a == i)-beta*(b == i))%7 == 0
            assert (3*z[i]-z[N[i]]-y[i]-(c == i)-beta*(d == i))%7 == 0
        assert (sum(y)+12*h)%7 == (sum(z)+12*h)%7 == 0
        assert (y[a]+z[c]+beta)%7 == 3 and (y[b]+z[d]+1-3*beta)%7 == 0
        assert sorted(y[i] for i in SITES if i not in (a, b)) == sorted(
            -z[i]%7 for i in SITES if i not in (c, d))
        norm = (1+h)**2+(beta+h)**2+10*h*h+sum((x+h)**2 for x in w)
        pairs = beta+y[a]+z[c]+beta*(y[b]+z[d])+sum(y[i]*z[i] for i in SITES)
        pairs += sum(t[i]*t[R[i]] for t, R in ((y, M), (z, N)) for i in SITES if i < R[i])
        energy = 3*(1+beta**2+sum(t*t for t in w))-2*pairs
        assert energy%7 == 0
        plus = energy%49 == 0
        minus = (energy-7*norm)%49 == 0
        assert not (plus and minus)
        if not (plus or minus):
            continue
        name = 'plus' if plus else 'minus'
        seen[name] += 1
        if any((i, M[i], N[i]).count(j) > 1 for i, j in ((a, c), (b, d))):
            continue
        if not row_possible(y, z, M, N, a, b, c, d, beta, h):
            continue
        if not row_possible(z, y, N, M, c, d, a, b, beta, h):
            continue
        if (a, b) == (c, d) and M[a] == b and N[a] == b:
            seen[name+' grid'] += 1
            if plus:
                assert beta == h == 1
                assert y == z == tuple(int(i in (a, b)) for i in SITES)
            continue
        assert minus and beta == 6 and p == '42'
        exceptions.add((marks, w))
        seen['exception'] += 1
    assert exceptions == set(orbit())
    assert seen == {'words': 14840, 'plus': 2956, 'minus': 1152,
                    'plus grid': 38, 'minus grid': 256, 'exception': 128}
    print(dict(seen), flush=True)


def exceptional_data():
    """The shell on Y, Z and the two marked X sites. Omitted X values vanish."""
    M, N, _ = labels((4, 2))
    a, b, c, d = MARK
    adj = [{M[i], i+12} for i in SITES] + [{i, N[i]+12} for i in SITES]
    adj.extend([{25, a, 12+c}, {24, b, 12+d}])
    for i in (24, 25):
        for j in adj[i]:
            adj[j].add(i)
    w = Y0+Z0+(1, -1)
    assert sum(Y0) == sum(Z0) == 0
    t = [3*v-sum(w[j] for j in adj[i]) for i, v in enumerate(w)]
    assert all(u%7 == 0 for u in t)
    f = [u//7 for u in t]
    assert f[24:] == [1, -1]
    assert sum(f) == 0 and sum(x*x for x in f) == 12
    assert sum(x*y for x, y in zip(f, w)) == 24
    gaps = [-4*v-sum(f[j] for j in adj[i]) for i, v in enumerate(f)]
    assert gaps[24:] == [-2, 2]
    assert [gaps[i] for i in (9, 14, 19, 16, 11, 6)] == [4, 4, 3, -4, -4, -3]
    return w, adj, f, gaps


def matchings():
    """The unused X sites match opposite Y and Z residues."""
    a, b, c, d = MARK
    M, N, _ = labels((4, 2))
    left = [[i for i in SITES if i not in (a, b) and Y0[i] == t] for t in range(-3, 4)]
    right = [[j for j in SITES if j not in (c, d) and Z0[j] == -t] for t in range(-3, 4)]
    assert list(map(len, left)) == list(map(len, right))
    for blocks in product(*(permutations(v) for v in right)):
        sigma = [-1]*12
        sigma[a], sigma[b] = c, d
        for u, v in zip(left, blocks):
            for i, j in zip(u, v):
                sigma[i] = j
        if all((i, M[i], N[i]).count(sigma[i]) <= 1 for i in SITES):
            yield sigma


def shapes(gaps, forced):
    """Positive counts minus negative counts equal gaps in one wing."""
    free = [i for i in SITES if i not in forced]
    extra = 12-sum(max(0, x) for x in gaps)
    for slots in combinations_with_replacement(free, extra):
        yield ([max(0, x)+slots.count(i) for i, x in enumerate(gaps)],
               [max(0, -x)+slots.count(i) for i, x in enumerate(gaps)])


def contacts(w, adj, f, gaps, sigma):
    left = [(i, j) for i, j in combinations(SITES, 2) if j not in adj[i]]
    right = [(i, j) for i, j in combinations(range(12, 24), 2) if j not in adj[i]]
    assert len(left) == len(right) == 60
    need = [1]*120
    for i in SITES:
        for j in range(12, 24):
            need.append(2-(j in adj[i])-len(adj[i] & adj[j])-(sigma[i]+12 == j and i not in MARK[:2]))
    for i in (24, 25):
        need.extend(2-(j in adj[i])-len(adj[i] & adj[j]) for j in range(24))
    assert len(need) == 312 and min(need) >= 0
    options = []
    triples = {1: (9, 14, 19), -1: (16, 11, 6)}
    groups = ((1, 1, 0), (1, 0, 1), (0, 1, 1), (0, 1, 0))
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            rows = [i, 60+j] + [120+12*a+b-12 for a in x for b in y]
            for r in (24, 25, None):
                sites = set(x+y) if r is None else set(x+y+(r,))
                total = sum(w[k] for k in sites)
                if total%7:
                    continue
                if any((k in sites)+len(t & sites) > 2 for k, t in enumerate(adj)):
                    continue
                opt = rows[:]
                if r is not None:
                    opt.extend(264+24*(r-24)+k for k in x+y)
                if any(not need[k] for k in opt):
                    continue
                sign = -total//7
                if sign:
                    assert abs(sign) == 1
                    pattern = tuple(int(k in sites) for k in triples[sign])
                    if pattern not in groups or any(k in sites for k in triples[-sign]):
                        continue
                    if sign*sum(f[k] for k in sites) > 2:
                        continue
                    opt.extend(312+24*(sign < 0)+k for k in x+y)
                    opt.append(360+4*(sign < 0)+groups.index(pattern))
                    # For site i, count positives meeting i and negatives missing i.
                    for index in (24, 25):
                        if (index == r) == (sign > 0):
                            opt.append(368+index-24)
                assert len(set(opt)) == len(opt) <= 17
                options.append(opt)
    return need+[2, 2, 1, 1]*2+[6+x for x in gaps[24:]], options


def data():
    w, adj, f, gaps = exceptional_data()
    rows = [p+r+q+s for (p, q), (r, s) in product(shapes(gaps[:12], (9, 11, 6)),
                                                 shapes(gaps[12:24], (2, 7, 4)))]
    perms = list(matchings())
    assert (len(rows), len(perms)) == (7425, 24)
    yield str(len(rows))
    for row in rows:
        yield ' '.join(map(str, row))
    for sigma in perms:
        need, options = contacts(w, adj, f, gaps, sigma)
        yield ' '.join(map(str, [len(options)]+need))
        for opt in options:
            yield ' '.join(map(str, [len(opt)]+opt))


def main():
    with TemporaryDirectory() as temp:
        def compile_cpp(source):
            path = Path(temp)/source
            run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                 str(Path(__file__).with_name(source+'.cpp')), '-o', str(path)], check=True)
            return path
        classify(check_output([compile_cpp('wing_words')], text=True).splitlines())
        result = check_output([compile_cpp('signed_cover')], text=True, input='\n'.join(data()))
        assert result.split() == ['24', '178200']
        print('24 permutations, 178200 shape cases, no covers')


if __name__ == '__main__':
    main()
