#!/usr/bin/env python3
"""Finite checks for the lemmas on tubes in PROOF.md.  Needs networkx.  About half a minute.  The proof does not depend on them.

Lemma 3: 3n-7 edges, planar, 3-connected, no separating triangle, opposite rim vertices never adjacent, and part 4.
Lemma 5: every split Z,X1,X2 of a tube, for all words with at most 5 letters and at most 13 vertices.
         Controls: the statement must fail for the empty word and for the word 0, which the lemma excludes.
Lemma 4: every way to glue two tubes J(vy), J(vy') along J(v) with a planar union.  y,y' must agree in the first n-2 letters.
"""
import itertools, sys, time
import networkx as nx

def steps(word, p=0):
    s = []
    for e in word:
        if e: s.append((p, 0))
        p = (p + 1) % 4; s.append((p, 1))      # second entry: the step completes a letter
    return s

def tube(word):
    """graph, rim, new vertices in order, set of pairs that were opposite on the rim at some moment, list of rims before each step"""
    G = nx.Graph([("z", i) for i in range(4)] + [(i, (i + 1) % 4) for i in range(4)])
    rim = [0, 1, 2, 3]; born = []; opp = {(0, 2), (1, 3)}; rims = []
    for n, (q, _) in enumerate(steps(word), start=4):
        rims.append(list(rim))
        for r in (q - 1, q, q + 1): G.add_edge(n, rim[r % 4])
        rim[q] = n; born.append(n); opp |= {(rim[0], rim[2]), (rim[1], rim[3])}
    return G, rim, born, opp, rims

def lemma3(word):
    G, rim, born, opp, rims = tube(word); n = len(G)
    assert G.number_of_edges() == 3 * n - 7 and nx.check_planarity(G)[0] and nx.node_connectivity(G) == 3
    assert not any(G.has_edge(a, b) for a, b in opp)
    for T in itertools.combinations(G, 3):
        if all(G.has_edge(a, b) for a, b in itertools.combinations(T, 2)):
            H = G.copy(); H.remove_nodes_from(T); assert nx.is_connected(H)
    st = steps(word)
    for i in range(len(st)):                   # J = the partial tube before step i
        whole = sum(f for _, f in st[i:]) - (1 if i and st[i - 1][1] == 0 else 0)
        if whole >= 2:
            R = born[i:]; assert nx.is_connected(G.subgraph(R)) and all(any(G.has_edge(t, a) for a in R) for t in rims[i])

def lemma5(word):
    """number of splits, number of splits in which neither side is the last vertex alone"""
    G, rim, born, _, _ = tube(word); V = list(G); ix = {v: i for i, v in enumerate(V)}; n = len(V)
    nb = [sum(1 << ix[u] for u in G[v]) for v in V]; full = (1 << n) - 1; last = 1 << ix[born[-1]] if born else 0
    total = bad = 0
    for Z in range(1 << n):
        r = rest = full & ~Z; comps = []
        while r:
            c = f = r & -r
            while f:
                i = (f & -f).bit_length() - 1; f &= f - 1; new = nb[i] & rest & ~c; c |= new; f |= new
            comps.append(c); r &= ~c
        if len(comps) < 2: continue
        def slack(X):
            inside = cross = 0
            for i in range(n):
                if X >> i & 1: inside += bin(nb[i] & X).count("1"); cross += bin(nb[i] & Z).count("1")
            return 3 * bin(X).count("1") - inside // 2 - cross
        sl = [slack(c) for c in comps]; k = len(comps)
        for m in range(1, 1 << (k - 1)):
            X1 = sum(comps[i] for i in range(k) if m >> i & 1); X2 = rest & ~X1
            s1 = sum(sl[i] for i in range(k) if m >> i & 1)
            if s1 >= 0 and sum(sl) - s1 >= 0: total += 1; bad += X1 != last and X2 != last
    return total, bad

def lemma4(v, n):
    """least number of common first letters over all pairs y != y' that have a planar common continuation"""
    least = n; J = set(tube(v)[0]); rim0 = tube(v)[1]; planar = 0
    for y, y2 in itertools.permutations(itertools.product((0, 1), repeat=n), 2):
        G = tube(v + y)[0]; new = [x for x in G if x not in J]; S = [q for q, _ in steps(y2, len(v) % 4)]
        def extend(i, H, rim, used):
            if i == len(S): return True
            q = S[i]
            for c in [x for x in new if x not in used] + [("fresh", i)]:
                H2 = H.copy(); H2.add_edges_from((c, rim[r % 4]) for r in (q - 1, q, q + 1))
                if nx.check_planarity(H2)[0]:
                    r2 = list(rim); r2[q] = c
                    if extend(i + 1, H2, r2, used | {c}): return True
            return False
        if extend(0, G, list(rim0), frozenset()):
            planar += 1; least = min(least, next(i for i in range(n) if y[i] != y2[i]))
    return planar, least

if __name__ == "__main__":
    t0 = time.time(); words = lambda k: itertools.product((0, 1), repeat=k)
    c = 0
    for k in range(7):
        for w in words(k): lemma3(w); c += 1
    print(f"Lemma 3: {c} tubes with at most 6 letters, {time.time()-t0:.0f}s", flush=True)
    assert lemma5(())[1] > 0 and lemma5((0,))[1] > 0; print("Lemma 5 controls: fails for the empty word and for 0, as it should")
    for k in range(2, 6):
        sel = [w for w in words(k) if 5 + len(steps(w)) <= 13]; res = [lemma5(w) for w in sel]; assert all(b == 0 for _, b in res)
        print(f"Lemma 5: {len(sel)} words of {k} letters, {sum(a for a, _ in res)} splits, all have the last vertex alone on one side, {time.time()-t0:.0f}s", flush=True)
    for k, n in ((0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (0, 4)):
        for v in words(k):
            planar, least = lemma4(v, n); assert least >= n - 2
        print(f"Lemma 4: |v|={k}, n={n}: planar unions exist, common prefix at least {least} letters, {time.time()-t0:.0f}s", flush=True)
    print("all checks passed")
