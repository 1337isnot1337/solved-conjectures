"""Checks for PROOF.md (standard library only, a few seconds). Takes no arguments.

1. The graph Q: 21 vertices, 35 edges, not 3-colourable, and 3-colourable without any one edge.
2. The table: maximum degree at most 1 in each set, the 232 images, every vertex in exactly 120 of them.
3. The host graph G for N=1, 42 copies of Q and a few cliques Y: minimum degree and no K_{1,2,3}.
A failed check prints FAILED and gives exit status 1, also under python -O."""
import itertools, random, sys

def need(ok, what):
    if not ok: sys.exit("FAILED: " + what)

if len(sys.argv) != 1:
    print("usage: check.py", file=sys.stderr); sys.exit(2)

def graph(edges):
    G = {}
    for a, b in edges: G.setdefault(a, set()).add(b); G.setdefault(b, set()).add(a)
    return G

def colourable(G, k):
    order = []
    while len(order) < len(G): order.append(max((v for v in G if v not in order), key=lambda v: (len(G[v] & set(order)), len(G[v]))))
    col = {}
    def go(i):
        if i == len(order): return True
        for c in range(min(k, len(set(col.values())) + 1)):
            if all(col.get(u) != c for u in G[order[i]]):
                col[order[i]] = c
                if go(i + 1): return True
                del col[order[i]]
        return False
    return go(0)

def has_k123(G):
    """is there a vertex w and a K_{2,3} inside N(w)?"""
    ix = {v: i for i, v in enumerate(G)}; N = [sum(1 << ix[u] for u in G[v]) for v in G]
    for w in range(len(N)):
        S = N[w]
        while True:   # vertices of degree less than 2 in the rest cannot be used
            R = sum(1 << i for i in range(len(N)) if S >> i & 1 and (N[i] & S).bit_count() >= 2)
            if R == S: break
            S = R
        L = [i for i in range(len(N)) if S >> i & 1]
        if any((N[a] & N[b] & S).bit_count() >= 3 for a, b in itertools.combinations(L, 2)): return True
    return False

I = ('1', '2'); IJ = [i + j for i in I for j in I]
E = [('x', 'y'), ('x', 'd'), ('d', 'e1'), ('d', 'e2'), ('e1', 'e2')]
for t in IJ: E += [('z'+t, 'p'+t), ('z'+t, 'q'+t), ('p'+t, 'q'+t), ('p'+t, 'x'), ('q'+t, 'e'+t[0]), ('r'+t, 'z'+t), ('r'+t, 'y')]
for i in I: E.append(('r'+i+'1', 'r'+i+'2'))
Q = graph(E)
need(len(Q) == 21 and len({frozenset(e) for e in E}) == 35, "size of Q")
need(not colourable(Q, 3), "Q is 3-colourable")
need(all(colourable(graph([f for f in E if f != e]), 3) for e in E), "Q is not edge-critical")
need(not has_k123(Q), "K_{1,2,3} in Q")
print("Q: 21 vertices, 35 edges, 4-critical, no K_{1,2,3}")

TABLE = [(2, "y d e2 z21 z22 p11 p12 p21 p22 q11 q12 r11"), (6, "y d e2 z12 z21 z22 p11 p21 p22 q11 q12 r11"),
         (6, "y d e2 z12 z21 z22 p11 p12 p21 p22 q11 r11"), (10, "x e2 p22 q11 q12 q21 r11 r12 r21 r22"),
         (3, "x e1 e2 z11 z12 z21 z22 r11 r21"), (1, "x d z11 z12 z21 z22 q11 q12 q21 q22"), (1, "x y z11 z12 z21 z22 q11 q12 q21 q22")]
def image(v, swap, flip):
    if len(v) == 1: return v
    i = v[1]; o = {'1': '2', '2': '1'}
    return v[0] + (o[i] if swap else i) + ((o[v[2]] if flip[int(i) - 1] else v[2]) if len(v) == 3 else '')
W = []
for swap in (0, 1):
    for flip in itertools.product((0, 1), repeat=2):
        f = {v: image(v, swap, flip) for v in Q}
        need(set(f.values()) == set(Q) and all(f[b] in Q[f[a]] for a, b in E), "automorphism")
        for w, S in TABLE: W += [frozenset(f[v] for v in S.split())] * w
defect = lambda S: max(len(Q[v] & S) for v in S)
need(all(defect(S) == 1 for S in W), "maximum degree in a set")
need(len(W) == 232 and {v: sum(v in S for S in W) for v in Q} == {v: 120 for v in Q}, "covering numbers")
need(defect(W[0] | {'x'}) > 1, "negative control for the sets")
print("table: 232 sets of maximum degree 1, every vertex in exactly 120")

def host(W, L, copies, pis):
    e = [((a, c), (b, c)) for a, b in E for c in range(copies)]
    A = [('A', i) for i in range(L)]; B = [('B', j) for j in range(len(W))]; q = sorted(Q)
    e += [(a, b) for a in A for b in B] + [(('B', j), (v, c)) for j, S in enumerate(W) for v in S for c in range(copies)]
    for n, pi in enumerate(pis):
        Y = [('Y', n, 0), ('Y', n, 1)]; e.append(tuple(Y)); e += [(y, a) for y in Y for a in A]
        e += [(Y[h], (v, pi[h * 21 + i])) for h in (0, 1) for i, v in enumerate(q)]
    return graph(e)
rnd = random.Random(1); pis = [rnd.sample(range(42), 42) for _ in range(6)]
G = host(W, 120, 42, pis)
need(len(G) == 120 + 232 + 21 * 42 + 12 and min(len(G[v]) for v in G) >= 120, "minimum degree of G")
need(not has_k123(G), "K_{1,2,3} in G")
need(has_k123(host([W[0] | {'x', 'p11', 'q11', 'z11', 'y'}] * 3, 3, 1, [])), "negative control for K_{1,2,3}")
print("host graph:", len(G), "vertices, minimum degree at least 120, no K_{1,2,3}")
print("OK")
