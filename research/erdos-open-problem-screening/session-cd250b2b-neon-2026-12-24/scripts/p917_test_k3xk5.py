"""Check whether K_3 x K_5 (or K_3 x K_6) with ANY fixed sparse matching graph S
on non-edges of H can simultaneously satisfy the edge-deletion 5-coloring
conditions for ALL edges of H!

Key constraint for a matching edge (p, q) in S:
- V_p and V_q cannot BOTH be monochromatic of the same color c
  (i.e. NOT (L(p) == {c} and L(q) == {c})).
- For an edge uv in E(H), if L(u) == {c}, there must be a matching edge (u, q) in S
  such that c not in union_{z in N_H(q)} L(z) and L(q) != {c}.
  (Wait: what if |L(u)| >= 2? That's also allowed if u has witnesses for all colors in L(u),
  or internal edges inside V_u!)
Let's FIRST check what ALL valid colorings L of (K_3 x K_5) - (A0, B1) look like,
and whether ANY sparse graph S allows EVERY edge of K_3 x K_5 to have a valid coloring!
"""

from itertools import combinations


def find_all_L_for_edge(n, adj, u, v, max_solutions=200):
    """Find valid colorings L of H - uv (with c0 = 0, L(z) subset {0..4},
    0 not in L(z) for z in {u,v} U N(u) U N(v), L(z) disjoint L(z') on edges).
    Only consider SINGLETON L(z) for z not in {u, v}, and size 1 or 2 for u, v
    (actually let's allow size 1 or 2 for ALL z? No, for z not in {u,v}, shrinking
    L(z) to a singleton only relaxes neighbor constraints unless z needs 2 colors to
    avoid matching conflict; let's just check what singleton/pair colorings exist!).
    Actually, let's check ALL colorings where L(z) is a singleton for z not in {u, v},
    WAIT: if L(z) has size 2, it's STRICTLY MORE CONSTRAINED on neighbors!
    Wait: it's LESS constrained on matching conflicts (since L(p)={c} and L(q)={c}
    fails if |L(p)| >= 2!).
    Even simpler: just test if ANY vertex z gets a non-singleton L(z) in K_3 x K_5!
    Let's check ALL colorings of K_3 x K_5 - (A0, B1) where we only enforce:
    - L(z) != empty
    - L(z) & L(z') == 0 for zz' in E(H)
    - 0 not in L(z) for z in {u,v} U N(u) U N(v).
    Let's check the MAXIMUM size of |L(A0)|, |L(B1)| and how many colors A, B, C use!
    """
    nb_uv = {u, v} | adj[u] | adj[v]
    allowed = [30 if z in nb_uv else 31 for z in range(n)]
    # Check what color classes of A, B, C are possible in K_3 x K_5!
    # Wait: in K_3 x K_5, the vertices are (part p in 0..2, idx i in 0..r-1).
    # Let's just enumerate ALL proper 5-colorings c: V(H) -> {0..4} with
    # c(z) != 0 for z in nb_uv (which corresponds to picking one color from each L(z)),
    # AND then see what MAXIMAL sets L(z) can contain c(z)!
    # Wait: if L is ANY valid set-coloring, then picking ONE color from each L(z)
    # gives a proper 5-coloring with c(z) != 0 on nb_uv!
    # Better yet: let's directly find ALL proper 5-colorings c of K_3 x K_5
    # such that c(z) != 0 for z in nb_uv!
    order = [u, v] + sorted(adj[u] & adj[v]) + [z for z in range(n) if z not in {u, v} and z not in (adj[u] & adj[v])]
    col = [-1] * n
    sols = []

    def bt(idx):
        if idx == n:
            sols.append(tuple(col))
            return
        z = order[idx]
        used = 0
        for zp in adj[z]:
            if col[zp] != -1:
                used |= 1 << col[zp]
        avail = allowed[z] & ~used
        for c in range(5):
            if avail & (1 << c):
                col[z] = c
                bt(idx + 1)
                if len(sols) >= max_solutions:
                    return
        col[z] = -1

    bt(0)
    return sols


def categorical_product(k1, k2):
    n = k1 * k2
    adj = [set() for _ in range(n)]
    edges = []
    for i1 in range(k1):
        for j1 in range(k2):
            u = i1 * k2 + j1
            for i2 in range(i1 + 1, k1):
                for j2 in range(k2):
                    if j1 != j2:
                        v = i2 * k2 + j2
                        adj[u].add(v)
                        adj[v].add(u)
                        edges.append((u, v))
    return n, adj, edges


if __name__ == "__main__":
    n, adj, edges = categorical_product(3, 5)
    # Edge (A0, B1) = (0, 6)
    sols = find_all_L_for_edge(n, adj, 0, 6, max_solutions=100000)
    print(f"K_3 x K_5, edge (A0, B1): total proper 5-colorings with c!=0 on N[u]UN[v]: {len(sols)}")
    # Classify by (colors used in A, colors used in B, colors used in C) up to permutation of {1,2,3,4}
    patterns = {}
    for s in sols:
        A = s[0:5]
        B = s[5:10]
        C = s[10:15]
        cmap = {0: 0}
        nxt = [1]
        def canon(seq):
            out = []
            for x in seq:
                if x not in cmap:
                    cmap[x] = nxt[0]
                    nxt[0] += 1
                out.append(cmap[x])
            return tuple(out)
        pat = (canon(A), canon(B), canon(C))
        patterns[pat] = patterns.get(pat, 0) + 1
    print(f"Distinct canonical patterns (up to S_4 on colors 1..4): {len(patterns)}")
    for pat in sorted(patterns)[:30]:
        print(" ", pat)
    if len(patterns) > 30:
        print(f"  ... ({len(patterns) - 30} more)")
    # Check max number of colors in A, B, C!
    print("Max distinct colors in (A, B, C):",
          max(len(set(p[0])) for p in patterns),
          max(len(set(p[1])) for p in patterns),
          max(len(set(p[2])) for p in patterns))
    # Check if there is ANY pattern where A uses >= 3 colors AND B uses >= 3 colors
    three_each = [p for p in patterns if len(set(p[0])) >= 3 and len(set(p[1])) >= 3]
    print("Patterns with >=3 colors in A and >=3 in B:", len(three_each))
    # Check max size of set of colors in A union B union C, and check if A_0 can avoid sharing color with ALL other A_i!
    iso_A = [p for p in patterns if p[0].count(p[0][0]) == 1]
    print("Patterns where A_0 has a UNIQUE color among A_0..A_4:", len(iso_A))
    for p in iso_A[:10]:
        print("  iso_A:", p)
