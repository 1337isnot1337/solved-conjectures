"""Finite check of the sampling and reconstruction steps.

For a random cubic multigraph G the script builds a triangulated closed surface with a
pants decomposition P of type G, applies random flips to the triangulation (vertices are
punctures, so P becomes complicated relative to it), samples U from P and then tests

  1. the number of homotopy classes of U-arcs is at most the number of triangulation edges
     (= -3 chi of the punctured surface);
  2. all U-arcs in one class give the same path in G;
  3. gluing the image subgraphs D_c along U and folding returns exactly G.

Only integer combinatorics is used.   usage: reconstruct.py [seeds] [n] [flips factor]
"""
import random, sys
from collections import defaultdict, deque


def cubic(n, rnd):
    """Connected random cubic multigraph on n vertices: list of edges ((v,i),(w,j))."""
    while True:
        h = [(v, i) for v in range(n) for i in range(3)]
        rnd.shuffle(h)
        E = [(h[2*i], h[2*i+1]) for i in range(3*n//2)]
        adj = defaultdict(list)
        for a, b in E:
            adj[a[0]].append(b[0]); adj[b[0]].append(a[0])
        seen, st = {0}, [0]
        while st:
            for w in adj[st.pop()]:
                if w not in seen:
                    seen.add(w); st.append(w)
        if len(seen) == n:
            return E


class Tri:
    """Triangles are triples of darts; dart d has edge d//2, and d^1 is its reverse."""
    def __init__(self):
        self.tri = []; self.where = {}; self.x = []

    def edge(self):
        self.x.append(0); return 2*(len(self.x)-1)

    def add(self, a, b, c):
        t = len(self.tri); self.tri.append([a, b, c])
        for i, d in enumerate((a, b, c)):
            assert d not in self.where; self.where[d] = (t, i)

    def flip(self, e):
        (t, i), (s, j) = self.where[2*e], self.where[2*e+1]
        if t == s:
            return False
        a, b = self.tri[t][(i+1) % 3], self.tri[t][(i+2) % 3]
        c, d = self.tri[s][(j+1) % 3], self.tri[s][(j+2) % 3]
        X = self.x
        X[e] = max(X[a//2]+X[c//2], X[b//2]+X[d//2]) - X[e]
        self.tri[t] = [2*e, d, a]; self.tri[s] = [2*e+1, b, c]
        for u in (t, s):
            for k, q in enumerate(self.tri[u]):
                self.where[q] = (u, k)
        return True


def build(E, n):
    """Two hexagons per pair of pants; every curve carries two vertices and two edges."""
    T = Tri()
    side = {}
    for e, (a, b) in enumerate(E):
        f, h = T.edge(), T.edge()         # circle = f then h
        side[a] = (f, h, True); side[b] = (h ^ 1, f ^ 1, False)
    # side[(v,i)] = (dart in front hexagon, dart in back hexagon, push the curve to this side)
    for v in range(n):
        seam = [T.edge() for _ in range(3)]     # seam i goes from circle i to circle i+1
        for layer in (0, 1):
            # hexagon boundary: circle0, seam0, circle1, seam1, circle2, seam2
            if layer == 0:
                H = [side[v, 0][0], seam[0], side[v, 1][0], seam[1], side[v, 2][0], seam[2]]
                C = [0, None, 1, None, 2, None]
            else:
                H = [side[v, 0][1], seam[2] ^ 1, side[v, 2][1], seam[1] ^ 1, side[v, 1][1], seam[0] ^ 1]
                C = [0, None, 2, None, 1, None]
            # corner k is the start of H[k]; it lies on circle own[k]
            own = [C[k] if C[k] is not None else C[k-1] for k in range(6)]
            push = [side[v, o][2] for o in own]
            d1, d2, d3 = T.edge(), T.edge(), T.edge()   # corner1->3, 3->5, 5->1
            T.add(H[1], H[2], d1 ^ 1); T.add(H[3], H[4], d2 ^ 1); T.add(H[5], H[0], d3 ^ 1)
            T.add(d1, d2, d3)
            for d, (p, q) in ((d1, (1, 3)), (d2, (3, 5)), (d3, (5, 1))):
                T.x[d//2] += push[p] + push[q]
            if layer == 0:
                for i in range(3):
                    T.x[seam[i]//2] += push[2*i+1] + push[(2*i+2) % 6]
    return T


class UF(dict):
    def find(self, a):
        self.setdefault(a, a)
        while self[a] != a:
            self[a] = self[self[a]]; a = self[a]
        return a
    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b: self[a] = b


def same(g, h, a0, n):
    """Is there an isomorphism of labelled cubic graphs g -> h?  g is connected."""
    for v0 in range(n):
        f, q, good = {a0: v0}, deque([a0]), True
        while q and good:
            a = q.popleft()
            for l in (1, 2, 3):
                (b, r), (v, r2) = g[a, l], h[f[a], l]
                if b not in f:
                    f[b] = v; q.append(b)
                if r != r2 or f[b] != v:
                    good = False; break
        if good and len(f) == n and len(set(f.values())) == n:
            return True
    return False


def run(n, factor, seed, limit=60000):
    rnd = random.Random(seed)
    E = cubic(n, rnd); T = build(E, n); nE = len(T.x); X = T.x
    done = 0
    for _ in range(int(factor*nE)):
        e = rnd.randrange(nE); old = X[e]
        if T.flip(e):
            done += 1
            if sum(X) > limit:                 # undo growth beyond the limit
                T.flip(e)
    pos = lambda d, k: (d//2, k if d % 2 == 0 else X[d//2]-1-k)      # k-th point along dart d
    gap = lambda d, k: (d//2, k if d % 2 == 0 else X[d//2]-k)        # k-th gap along dart d
    curve, region = UF(), UF()
    corners = []
    for tr in T.tri:
        a, b, c = (X[d//2] for d in tr)
        assert (a+b+c) % 2 == 0 and a <= b+c and b <= a+c and c <= a+b
        cut = [(a+c-b)//2, (a+b-c)//2, (b+c-a)//2]      # arcs around the start of each dart
        corners.append(cut)
        for i in range(3):
            d, p = tr[i], tr[i-1]
            for k in range(cut[i]):                     # k-th arc around the start of d
                curve.join(pos(d, k), pos(p, X[p//2]-1-k))
                region.join(gap(d, k), gap(p, X[p//2]-k))
        region.join(gap(tr[0], cut[0]), gap(tr[1], cut[1]))
        region.join(gap(tr[1], cut[1]), gap(tr[2], cut[2]))
    curves = sorted({curve.find((e, k)) for e in range(nE) for k in range(X[e])})
    regions = sorted({region.find((e, k)) for e in range(nE) for k in range(X[e]+1)})
    assert len(curves) == 3*n//2 and len(regions) == n, (len(curves), len(regions))
    cid = {c: i for i, c in enumerate(curves)}; rid = {r: i for i, r in enumerate(regions)}
    C = lambda e, k: cid[curve.find((e, k))]
    R = lambda e, k: rid[region.find((e, k))]
    # Sides of a curve: transport the left side along the curve.
    left = {}
    nbr = defaultdict(list)
    for tr, cut in zip(T.tri, corners):
        for i in range(3):
            d, p = tr[i], tr[i-1]
            for k in range(cut[i]):
                u, w = pos(d, k), pos(p, X[p//2]-1-k)
                # going from u to w the start corner of d keeps to one fixed side; record
                # whether that side is "before" (gap k) or "after" (gap k+1) at each point
                nbr[u].append((w, (d % 2 == 0), (p % 2 == 1)))
                nbr[w].append((u, (p % 2 == 1), (d % 2 == 0)))
    for c in curves:
        left[c] = True; q = deque([c])                 # True: side 0 is the "before" side
        while q:
            u = q.popleft()
            for w, su, sw in nbr[u]:
                val = (sw if left[u] == su else not sw)
                if w in left: assert left[w] == val
                else: left[w] = val; q.append(w)
    ends = {}
    for (e, k), f in left.items():
        s = (R(e, k), R(e, k+1)) if f else (R(e, k+1), R(e, k))
        assert ends.setdefault(C(e, k), s) == s
    lab, cnt = {}, defaultdict(int)
    for c, s in sorted(ends.items()):
        for z in (0, 1):
            cnt[s[z]] += 1; lab[c, z] = cnt[s[z]]
    assert all(cnt[v] == 3 for v in range(n))
    # vertices of the triangulation (punctures) and the regions which contain them
    punct = UF()
    for tr in T.tri:
        for i in range(3):
            d, p = tr[i], tr[i-1]
            punct.join((d//2, d % 2), (p//2, 1-p % 2))
    out = []
    for eps in (0.5, 0.25, 0.1):
        U = {c for c in range(len(curves)) if rnd.random() < eps}
        # segments of edges between consecutive U points
        seg, S = {}, []
        for e in range(nE):
            pts = [k for k in range(X[e]) if C(e, k) in U]
            b = [-1] + pts + [X[e]]
            for i in range(len(b)-1):
                S.append((e, b[i], b[i+1]))
                for k in range(b[i]+1, b[i+1]+1): seg[e, k] = len(S)-1
        cl = UF()
        for i in range(len(S)): cl.find(i)
        for tr, cut in zip(T.tri, corners):
            for i in range(3):
                d, p = tr[i], tr[i-1]
                last = -1
                for k in range(cut[i]):
                    if C(*pos(d, k)) in U:
                        # strip between arc `last` (or the corner) and arc k
                        cl.join(seg[gap(d, k)], seg[gap(p, X[p//2]-k)]); last = k
        classes = defaultdict(list)
        for i in range(len(S)): classes[cl.find(i)].append(i)
        assert len(classes) <= nE
        def end(e, k, forward):
            """end marker of a segment: a side of a U-curve or a puncture"""
            if k == -1: return ('p', punct.find((e, 0)))
            if k == X[e]: return ('p', punct.find((e, 1)))
            s0_before = left[(e, k)]
            before = not forward
            return ('u', C(e, k), 0 if s0_before == before else 1)
        def walk(i):
            e, lo, hi = S[i]
            w = [end(e, lo, True), ('v', R(e, lo+1))]
            for k in range(lo+1, hi):
                w += [('c', C(e, k), 0 if left[(e, k)] else 1), ('v', R(e, k+1))]
            return w + [end(e, hi, False)]
        def rev(w):
            return [(q[0], q[1], 1-q[2]) if q[0] == 'c' else q for q in w[::-1]]
        # ---- encoder: only U, end markers and abstract labelled graphs D_c are passed on
        data, K, L = [], [], []
        for c, mem in classes.items():
            w = walk(mem[0]); wr = rev(w)
            assert all(walk(i) in (w, wr) for i in mem)
            vs = {}
            for q in w:
                if q[0] == 'v': vs.setdefault(q[1], len(vs))
            Ed = {q[1] for q in w if q[0] == 'c'}
            D = [(vs[ends[f][0]], lab[f, 0], vs[ends[f][1]], lab[f, 1]) for f in sorted(Ed)]
            data.append((w[0], w[-1], len(vs), D, vs[w[1][1]], vs[w[-2][1]])); K.append(len(Ed)); L.append(sum(q[0] == 'c' for q in w))
        Ulab = {(u, z): lab[u, z] for u in U for z in (0, 1)}
        # ---- decoder: glue and fold
        node = UF(); half = {}; queue = []; edges = {}
        def attach(x, l, eid, z): queue.append((x, l, eid, z))
        for u in U:
            for z in (0, 1): attach(('u', u, z), Ulab[u, z], ('U', u), z)
        for i, (s, t, m, D, a, b) in enumerate(data):
            queue.append(('J', s, ('d', i, a), None)); queue.append(('J', t, ('d', i, b), None))
            for j, (y, l, z, r) in enumerate(D):
                attach(('d', i, y), l, ('D', i, j), 0); attach(('d', i, z), r, ('D', i, j), 1)
        # an edge is stored by its two half-edges; identifying one pair identifies the other
        H = UF()
        nodeof = {}; labof = {}
        members = defaultdict(dict)
        work = deque()
        def merge_nodes(x, y):
            x, y = node.find(x), node.find(y)
            if x == y: return
            node[x] = y
            mx = members.pop(x, {})
            for l, h in mx.items(): put(y, l, h)
        def put(x, l, h):
            x = node.find(x)
            if l in members[x]: work.append((members[x][l], h))
            else: members[x][l] = h
        opp = lambda h: (h[0], 1-h[1])
        for q in queue:
            if q[0] == 'J': merge_nodes(q[1], q[2])
            else:
                x, l, eid, z = q
                nodeof[eid, z] = x; labof[eid, z] = l; put(x, l, (eid, z))
        while work:
            h1, h2 = work.popleft()
            if H.find(h1) == H.find(h2): continue
            H.join(h1, h2)
            o1, o2 = opp(h1), opp(h2)
            assert labof[o1] == labof[o2]
            merge_nodes(nodeof[o1], nodeof[o2]); work.append((o1, o2))
        nodes = {node.find(x) for x in nodeof.values()}
        got = defaultdict(int)
        for h in {H.find(h) for h in nodeof}:
            a, b = node.find(nodeof[h]), node.find(nodeof[opp(h)])
            got[(a, labof[h], b, labof[opp(h)])] += 1
        ok = len(nodes) == n and len(got) == 3*n and max(got.values()) == 1
        # compare with G through the obvious labelled map (decoder output versus truth)
        true = {}
        for c, s in ends.items():
            true[s[0], lab[c, 0]] = (s[1], lab[c, 1]); true[s[1], lab[c, 1]] = (s[0], lab[c, 0])
        g = {(a, l): (b, r) for (a, l, b, r) in got}
        iso = ok and same(g, true, next(iter(nodes)), n)
        out.append((eps, len(U), len(classes), nE, sum(K), max(K), max(L), iso))
        assert iso
    return done, sum(X), max(X), out


if __name__ == '__main__':
    seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    factor = float(sys.argv[3]) if len(sys.argv) > 3 else 3
    for s in range(seeds):
        d, tot, mx, out = run(n, factor, s)
        print(f'seed {s}: genus {n//2+1}, {d} flips, crossings {tot} (max on an edge {mx})')
        for eps, u, c, nE, K, kmax, lmax, iso in out:
            print(f'   eps {eps}: |U|={u}, classes {c} <= {nE}, sum k(c) = {K}, max k(c) = {kmax}, longest path {lmax}, G recovered: {iso}')
