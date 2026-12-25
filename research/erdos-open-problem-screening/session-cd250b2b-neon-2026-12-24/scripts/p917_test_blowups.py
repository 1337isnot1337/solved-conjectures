r"""Test whether dense blow-up skeletons H (density > 1/4) satisfy the necessary
5-coloring + witness-block conditions for 6-criticality, using pure Python backtracking.
"""

from itertools import combinations


def check_edge_colorable(n, adj, u, v, require_witness=True):
    """Find nonempty L(z) subset {0..4} (as bitmasks 1..31) such that:
    - L(z) & L(z') == 0 for zz' in E(H)
    - bit 0 not in L(z) for z in {u, v} U adj[u] U adj[v]
    - if require_witness: for endp in (u, v), if L(endp) == {c},
      there exists q not in {endp} U adj[endp] such that:
        c not in union_{z in adj[q]} L(z)  AND  L(q) & ~(1 << c) != 0.
    Wait: ALSO check if a NON-singleton L(endp) = {c1, c2} works!
    Note: for a pure independent-set blowup V_u, even if |L(u)| == 2,
    if x in V_u has color 0, x cannot be recolored to c1 OR c2, so x needs
    witnesses of BOTH c1 and c2 outside V_u!
    Actually let's check BOTH versions:
    - weak: only constrain singleton L(u) (allows internal edges in V_u if |L(u)|>=2)
    - strong: EVERY color c in L(u) must have a witness block q! (for independent V_u!)
    """
    nb_uv = {u, v} | adj[u] | adj[v]
    # Order vertices: u, v, common neighbors, then by degree desc
    common = sorted(adj[u] & adj[v])
    rest = [z for z in range(n) if z not in {u, v} and z not in common]
    rest.sort(key=lambda z: -len(adj[z]))
    order = [u, v] + common + rest

    # Allowed masks: first try SINGLETON masks? No, allow all subsets!
    # Wait: if L(z) is enlarged, it only makes constraints HARDER, EXCEPT
    # for L(u), L(v) where enlarging avoids singleton trigger, and for L(q) where
    # enlarging helps L(q) != {c}.
    # Wait: for any z NOT in {u, v}, we can still test all nonempty subsets!
    # Better: assign 1..31 (or 2,4,6,...,30 for nb_uv). Wait: 31^15 is too big
    # if we don't prune, so use forward checking!
    allowed = [30 if z in nb_uv else 31 for z in range(n)]  # bitmask of ALLOWED COLORS
    # Represent L(z) by choosing a nonempty subset of currently available colors.
    # Notice: for z not in {u, v}, if we want to minimize forbidden colors on neighbors,
    # it suffices for z != u, v to pick a SINGLETON color UNLESS z is a witness q
    # needing a color != c! Wait: if z is a witness q for color c, we need L(q) != {c},
    # which is satisfied by picking a singleton {c'} with c' != c!
    # WAIT A SECOND!
    # Think about that!
    # Replacing L(z) (for z not in {u, v}) by ANY singleton {c'} subset L(z) (picking c' != c
    # if z is witness for c) ONLY RELAXES disjointness constraints on neighbors of z!
    #Wait: what if z is witness for TWO colors c1, c2 (say c1 for u and c2 for v)?
    # Even then, picking a singleton {c3} != c1, c2 works if |L(z)| >= 3 or c3 in L(z);
    # if L(z) == {c1, c2}, z needs TWO colors in L(z)!
    # Still, |L(z)| <= 2 suffices for z not in {u, v}! And for z in {u, v}, |L(z)| <= 2
    # (actually any subset of {1,2,3,4}).
    # Let's check with FULL generality on small n, and singleton/pair on larger n!

    L = [0] * n
    non_nbs_u = [q for q in range(n) if q != u and q not in adj[u]]
    non_nbs_v = [q for q in range(n) if q != v and q not in adj[v]]

    def witness_ok_partial(endp, non_nbs):
        mask = L[endp]
        if mask.bit_count() != 1:
            return True
        cbit = mask
        for q in non_nbs:
            # Check if q COULD still be a witness
            if L[q] != 0 and (L[q] & ~cbit) == 0:
                continue
            ok = True
            for z in adj[q]:
                if L[z] & cbit:
                    ok = False
                    break
            if ok:
                return True
        return False

    def bt(idx):
        if idx == n:
            if require_witness:
                return witness_ok_partial(u, non_nbs_u) and witness_ok_partial(v, non_nbs_v)
            return True
        z = order[idx]
        # Available colors for z
        avail = allowed[z]
        for zp in adj[z]:
            avail &= ~L[zp]
        if avail == 0:
            return False
        # Generate candidate masks for L[z]:
        # Singletons first, then pairs (and for u, v all subsets)
        bits = [1 << c for c in range(5) if avail & (1 << c)]
        cands = list(bits)
        if z in (u, v):
            for r in range(2, len(bits) + 1):
                for comb in combinations(bits, r):
                    m = 0
                    for b in comb:
                        m |= b
                    cands.append(m)
        else:
            # Pairs only needed if z is witness for two different colors
            for b1, b2 in combinations(bits, 2):
                cands.append(b1 | b2)
        for m in cands:
            L[z] = m
            if idx >= 1 and require_witness:
                if not witness_ok_partial(u, non_nbs_u):
                    continue
                if not witness_ok_partial(v, non_nbs_v):
                    continue
            if bt(idx + 1):
                return True
        L[z] = 0
        return False

    ok = bt(0)
    if ok:
        return True, {z: [c for c in range(5) if L[z] & (1 << c)] for z in range(n)}
    return False, None


def categorical_product(k1, k2):
    n = k1 * k2
    edges = []
    for i1 in range(k1):
        for j1 in range(k2):
            u = i1 * k2 + j1
            for i2 in range(i1 + 1, k1):
                for j2 in range(k2):
                    if j1 != j2:
                        v = i2 * k2 + j2
                        edges.append((u, v))
    return n, edges


def test_graph(name, n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    dens = len(edges) / (n * n)
    ok_all = True
    failed = None
    sample = None
    # For symmetric graphs, just test first edge if vertex/edge transitive, else all
    for u, v in edges:
        ok, m = check_edge_colorable(n, adj, u, v, True)
        if not ok:
            ok_all = False
            failed = (u, v)
            break
        if sample is None:
            sample = ((u, v), m)
    print(f"{name}: n={n}, e={len(edges)}, e/n^2={dens:.5f}, all_ok={ok_all}, failed={failed}")
    if ok_all and sample:
        uv, m = sample
        print(f"  edge {uv}: L(u)={m[uv[0]]}, L(v)={m[uv[1]]}")
        print("  full L:", m)


if __name__ == "__main__":
    for k1, k2 in [(3, 4), (3, 5), (3, 6), (4, 4), (4, 5)]:
        n, edges = categorical_product(k1, k2)
        # Edge-transitive! Just test edge 0 first for speed
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        ok, m = check_edge_colorable(n, adj, edges[0][0], edges[0][1], True)
        print(f"K_{k1} x K_{k2}: n={n}, e={len(edges)}, e/n^2={len(edges)/(n*n):.5f}, edge0_ok={ok}")
        if ok:
            print(f"  edge {edges[0]}: L(u)={m[edges[0][0]]}, L(v)={m[edges[0][1]]}")
            print("  full L:", m)
