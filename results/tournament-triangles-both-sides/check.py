"""Checks for PROOF.md, Python standard library only.

1. The eight-vertex example in Section 4.
2. The coloring of Section 3 on random tournaments in which every vertex has a transitive
   out-neighborhood or a transitive in-neighborhood. Every admissible choice of the pair d, c
   and of x is tried, and each resulting class is tested for cyclic triangles.

The random part illustrates the proof. It is not a substitute for it.
Usage: python3 check.py [seconds] [seed]
"""
import itertools as it, random, sys, time

def cyclic(D, i, j, k): return D[i][j] == D[j][k] == D[k][i]
def transitive(D, S): return not any(cyclic(D, *t) for t in it.combinations(S, 3))
def order(D, S): return sorted(S, key=lambda v: -sum(D[v][u] for u in S))

def example():
    out = ["13457", "245", "06", "12567", "236", "247", "0157", "124"]
    n = 8; D = [[str(j) in out[i] for j in range(n)] for i in range(n)]
    assert all(D[i][j] != D[j][i] for i, j in it.combinations(range(n), 2)) and not any(D[i][i] for i in range(n))
    for v in range(n):
        assert transitive(D, [u for u in range(n) if D[v][u]]) or transitive(D, [u for u in range(n) if D[u][v]])
    parts = lambda s: ([v for v in range(n) if s >> v & 1], [v for v in range(n) if not s >> v & 1])
    assert not any(all(transitive(D, p) for p in parts(s)) for s in range(1 << n))
    assert any(transitive(D, p) and any(all(transitive(D, [q[i] for i in range(len(q)) if (r >> i & 1) == b]) for b in (0, 1))
               for r in range(1 << len(q))) for s in range(1 << n) for p, q in [parts(s)])

def extend(D, side, s, rng):
    """Add one vertex on side s, choosing its arcs at random by backtracking. None if impossible."""
    n = len(D); us = list(range(n)); rng.shuffle(us); val = {}
    def bad(u):
        done = [w for w in val if w != u]
        for w in done:                      # triangles {v, u, w} inside a neighborhood of an old vertex z
            if val[u] == D[u][w] == (not val[w]):
                for z in range(n):
                    if z in (u, w) or z not in val: continue
                    if side[z] and D[z][u] and D[z][w] and not val[z]: return True
                    if not side[z] and D[u][z] and D[w][z] and val[z]: return True
        T = [w for w in val if val[w] == s]  # out-neighbors (side A) or in-neighbors (side B) of the new vertex
        if val[u] == s and any(cyclic(D, u, p, q) for p, q in it.combinations([w for w in T if w != u], 2)): return True
        for p, q in it.combinations(done, 2):   # u itself as the vertex z
            if val[p] != val[q] and (val[p] == D[p][q] == (not val[q]) or val[q] == D[q][p] == (not val[p])):
                if side[u] and D[u][p] and D[u][q] and not val[u]: return True
                if not side[u] and D[p][u] and D[q][u] and val[u]: return True
        return False
    budget = [400]
    def go(i):                              # val[u] is True when the new vertex dominates u
        if i == n: return True
        budget[0] -= 1
        if budget[0] < 0: return False
        for x in rng.sample((True, False), 2):
            val[us[i]] = x
            if not bad(us[i]) and go(i + 1): return True
            del val[us[i]]
        return False
    if not go(0): return None
    E = [row + [not val[i]] for i, row in enumerate(D)]; E.append([val[i] for i in range(n)] + [False]); return E

def components(D, S):
    out, cur, k, tot = [], [], 0, 0; N = len(S)
    for v in order(D, S):
        cur.append(v); k += 1; tot += sum(D[v][u] for u in S)
        if tot == k * (k - 1) // 2 + k * (N - k): out.append(cur); cur = []
    return out

def round_order(D, S):
    v = S[0]; o = [v] + order(D, [u for u in S if D[v][u]]) + order(D, [u for u in S if D[u][v]]); m = len(o)
    for i in range(m):
        r = sum(D[o[i]][u] for u in S)
        assert 1 <= r <= m - 2 and all(D[o[i]][o[(i + h) % m]] == (h <= r) for h in range(1, m)), "Lemma 2"
    return o

def color(D, side, count):
    n = len(D); A = [v for v in range(n) if side[v]]; B = [v for v in range(n) if not side[v]]
    if transitive(D, A) or transitive(D, B): return
    CA, CB = components(D, A), components(D, B); A1, A2 = CA[0], sum(CA[1:], []); B1, B2 = CB[-1], sum(CB[:-1], [])
    round_order(D, A1); o = round_order(D, B1); m = len(o); J = {a: {b for b in B if D[a][b]} for a in A1}
    assert all(J[a] <= set(B1) or not J[a] & set(B1) for a in A1), "Lemma 3"
    free = [i for i in range(m) if not any(o[i - 1] in J[a] and o[i] in J[a] for a in A1)]
    count["free pair" if free else "no free pair"] += 1; count["A2 and B2 nonempty"] += bool(A2 and B2)
    for i in free or range(m):
        c = o[i]; G = order(D, [b for b in B1 if D[b][c]]); Gp = [c] + [b for b in B1 if D[c][b]]; g = G[0]
        I = order(D, [a for a in A1 if g in J[a]])
        for x in [I[-1]] if I else A1:
            H = [x] + [a for a in A1 if D[x][a]]
            Xp = [a for a in H if not J[a] & set(Gp) or (g in J[a] and c not in J[a])]
            K = [[a for a in A1 if D[a][x]] + A2, [a for a in H if a not in Xp] + B2 + G, Xp + Gp]
            assert sorted(sum(K, [])) == list(range(n)) and all(transitive(D, k) for k in K), (D, side)
            count["colorings"] += 1

def main():
    secs = float(sys.argv[1]) if len(sys.argv) > 1 else 20; rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    example(); print("eight-vertex example verified")
    count = dict.fromkeys(["tournaments", "free pair", "no free pair", "A2 and B2 nonempty", "colorings"], 0); end = time.time() + secs
    C3 = lambda k: [[(j - i) % 3 == 1 for j in range(3)] for i in range(3)]
    while time.time() < end:
        # start from a cyclic triangle on each side, joined at random, and add vertices one at a time
        D = C3(0); side = [True] * 3
        for s in (False,) * 3 + tuple(rng.random() < .5 for _ in range(rng.randint(0, 9))):
            E = extend(D, side, s, rng)
            if E is None: break
            D = E; side = side + [s]
        for v in range(len(D)):
            assert transitive(D, [u for u in range(len(D)) if (D[v][u] if side[v] else D[u][v])]), "sampler"
        count["tournaments"] += 1; color(D, side, count)
    print(count)

if __name__ == "__main__": main()
