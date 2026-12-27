"""Finite checks for the odd shared-neighbor expanded-tree proof.

Run with Python 3.10 or later. No third-party packages are needed.
These checks verify the finite combinatorial structures, bounds and algebraic
identities used in README.md, PAIRS.md and PROOF.md. They do not prove the
asymptotic theorem.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import ceil, comb


def check_arrows(r):
    """Exhaustively classify self-loop-free functional digraphs on r vertices."""
    vertices = set(range(r))
    options = [sorted(vertices - {i}) for i in range(r)]
    counts = Counter()
    for arrows in product(*options):
        sources = vertices - set(arrows)
        seen = set()
        for v in sources:
            while v not in seen:
                seen.add(v)
                v = arrows[v]
        seeds = len(sources)
        while seen != vertices:
            seeds += 1
            v = min(vertices - seen)
            while v not in seen:
                seen.add(v)
                v = arrows[v]
        if seeds < r - 2:
            counts["lower"] += 1
        elif len(set(arrows)) == 2:
            u, v = set(arrows)
            assert arrows[u] == v and arrows[v] == u
            counts["pair"] += 1
        else:
            assert r == 4 and all(arrows[arrows[i]] == i for i in range(r))
            counts["double"] += 1
    assert sum(counts.values()) == (r - 1) ** r
    assert counts["pair"] == comb(r, 2) * 2 ** (r - 2)
    assert counts["double"] == (3 if r == 4 else 0)
    print(
        f"arrows r={r}: total={sum(counts.values())} "
        f"pair={counts['pair']} double={counts['double']}"
    )


def build_h1(k):
    """Construct H_1 (d-regular on 2k-1 vertices) for odd k >= 3."""
    assert k >= 3 and k % 2 == 1
    d = k - 1
    l = d // 2
    n = 2 * d + 1
    adj = [0] * n
    z = 2 * d
    for i in range(d):
        for j in range(d):
            if i == j and i < l:
                continue
            u, v = i, d + j
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    for i in range(l):
        for u in (i, d + i):
            adj[u] |= 1 << z
            adj[z] |= 1 << u
    assert all(a.bit_count() == d for a in adj)
    return adj


def build_h2(k):
    """Construct H_2 = 2 K_k for odd k >= 3."""
    assert k >= 3 and k % 2 == 1
    n = 2 * k
    adj = [0] * n
    for offset in (0, k):
        for i in range(k):
            for j in range(i + 1, k):
                u, v = offset + i, offset + j
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    assert all(a.bit_count() == k - 1 for a in adj)
    return adj


def count_triangles(adj):
    n = len(adj)
    total = 0
    for u in range(n):
        nu = adj[u]
        for v in range(u + 1, n):
            if (nu >> v) & 1:
                common = nu & adj[v]
                # count w > v
                common >>= (v + 1)
                total += common.bit_count()
    return total


def max_matching(adj):
    """Exact maximum matching size by bitmask DP."""
    n = len(adj)
    memo = {0: 0}

    def solve(mask):
        if mask in memo:
            return memo[mask]
        low = mask & -mask
        v = low.bit_length() - 1
        rest = mask ^ low
        best = solve(rest)
        nbrs = adj[v] & rest
        while nbrs:
            bit = nbrs & -nbrs
            best = max(best, 1 + solve(rest ^ bit))
            nbrs ^= bit
        memo[mask] = best
        return best

    return solve((1 << n) - 1)


def has_two_disjoint_d_stars(adj, d):
    n = len(adj)
    stars = []
    for c in range(n):
        if adj[c].bit_count() == d:
            stars.append((1 << c) | adj[c])
    for i in range(len(stars)):
        for j in range(i + 1, len(stars)):
            if (stars[i] & stars[j]) == 0:
                return True
    return False


def check_graph_bound_k3():
    """Exhaustively check the Tutte-Berge graph bound (parts 1-3) for k=3 (d=2) on <= 7 vertices."""
    d, l, m, M = 2, 1, 5, 6
    checked = 0
    eq_m_no_2stars = 0
    gt_m = 0
    for n in range(1, 8):
        edges = list(combinations(range(n), 2))
        # Generate all simple graphs with max degree <= 2 on n vertices
        adj = [0] * n
        deg = [0] * n

        def gen(idx, ecnt):
            nonlocal checked, eq_m_no_2stars, gt_m
            if idx == len(edges):
                nu = max_matching(adj)
                if nu > d:
                    return
                checked += 1
                assert ecnt <= d * nu + 2 * l <= M
                noniso = [v for v in range(n) if deg[v] > 0]
                if ecnt > m:
                    gt_m += 1
                    assert ecnt == M and len(noniso) == 6
                    # Must be 2 K_3
                    assert all(deg[v] == 2 for v in noniso)
                    assert count_triangles(adj) == 2
                elif ecnt == m and not has_two_disjoint_d_stars(adj, d):
                    eq_m_no_2stars += 1
                    assert len(noniso) == 2 * d + 1 == 5
                    assert all(deg[v] == 2 for v in noniso)
                    assert nu == d
                    assert count_triangles(adj) == 0  # unique C_5 = H_1
                return
            u, v = edges[idx]
            gen(idx + 1, ecnt)
            if deg[u] < d and deg[v] < d:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                deg[u] += 1
                deg[v] += 1
                gen(idx + 1, ecnt + 1)
                adj[u] ^= 1 << v
                adj[v] ^= 1 << u
                deg[u] -= 1
                deg[v] -= 1

        gen(0, 0)
    assert gt_m > 0 and eq_m_no_2stars > 0
    print(
        f"graph_bound k=3 (n<=7): checked={checked} gt_m={gt_m} "
        f"eq_m_no_2stars={eq_m_no_2stars}"
    )


def canonical_graph(adj):
    """Canonical edge tuple for small graphs (n=9) via degree/triangle-filtered search."""
    n = len(adj)
    # Use vertex invariants to prune automorphism search: (deg, triangles_through_v)
    tri = [0] * n
    for u in range(n):
        nu = adj[u]
        t = 0
        for v in range(n):
            if (nu >> v) & 1:
                t += (nu & adj[v]).bit_count()
        tri[u] = t // 2
    return (count_triangles(adj), tuple(sorted(tri)))


def is_isomorphic(adj1, adj2):
    n = len(adj1)
    if len(adj2) != n:
        return False
    if canonical_graph(adj1) != canonical_graph(adj2):
        return False

    # Backtracking isomorphism test
    inv1 = []
    inv2 = []
    for adj, inv in ((adj1, inv1), (adj2, inv2)):
        for u in range(n):
            t = sum((adj[u] & adj[v]).bit_count() for v in range(n) if (adj[u] >> v) & 1) // 2
            inv.append((adj[u].bit_count(), t))

    order = sorted(range(n), key=lambda u: inv1[u])
    mapping = [-1] * n
    used = [False] * n

    def bt(pos):
        if pos == n:
            return True
        u = order[pos]
        for v in range(n):
            if used[v] or inv2[v] != inv1[u]:
                continue
            ok = True
            for prev_pos in range(pos):
                pu = order[prev_pos]
                pv = mapping[pu]
                if ((adj1[u] >> pu) & 1) != ((adj2[v] >> pv) & 1):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                used[v] = True
                if bt(pos + 1):
                    return True
                used[v] = False
                mapping[u] = -1
        return False

    return bt(0)


def check_chung_frankl_k5():
    """Verify Chung-Frankl Theorem 5.2 for all 4-regular graphs on 9 vertices.

    Fix vertex 0 adjacent to {1,2,3,4} and nonadjacent to {5,6,7,8}; enumerate all
    completions up to vertex labels, confirm nu(H)=4, tau_3(H) >= 2, and every
    achiever with tau_3(H) == 2 is isomorphic to H_1(5).
    """
    n = 9
    h1 = build_h1(5)
    assert count_triangles(h1) == 2 and max_matching(h1) == 4

    # Fix N(0) = {1,2,3,4}. Remaining edges lie on {1..8} with target degrees:
    # deg_rem[1..4] = 3, deg_rem[5..8] = 4.
    # Let's break symmetry inside {5,6,7,8} and {1,2,3,4} only lightly, or note that
    # the induced graph on {5,6,7,8} (4 vertices, <= 6 edges) has only 11 isomorphism types!
    # Generating all 11 graphs on {5,6,7,8} up to relabeling, then completing edges
    # between {5..8} and {1..4} and inside {1..4} is fast and exact.
    sub4_edges = list(combinations(range(4), 2))
    sub4_reps = []
    seen_sub4 = []
    for mask in range(1 << 6):
        a = [0] * 4
        for idx, (u, v) in enumerate(sub4_edges):
            if (mask >> idx) & 1:
                a[u] |= 1 << v
                a[v] |= 1 << u
        # Check if isomorphic to an existing rep
        dup = False
        for b in seen_sub4:
            for p in permutations(range(4)):
                if all(((a[u] >> v) & 1) == ((b[p[u]] >> p[v]) & 1) for u in range(4) for v in range(u + 1, 4)):
                    dup = True
                    break
            if dup:
                break
        if not dup:
            seen_sub4.append(a)
            sub4_reps.append(a)
    assert len(sub4_reps) == 11

    total_graphs = 0
    min_tri = 999
    min_graphs = []
    # Cross edges between {5,6,7,8} and {1,2,3,4}, then internal edges in {1,2,3,4}
    for sub4 in sub4_reps:
        # Vertex 5+i needs req[i] = 4 - deg_sub4(i) neighbors in {1,2,3,4}
        req = [4 - sub4[i].bit_count() for i in range(4)]
        # Choices of subsets of {1,2,3,4} of size req[i] for each i in 0..3
        choices = [list(combinations(range(1, 5), r)) for r in req]
        for pick in product(*choices):
            # Compute remaining degree needed inside {1,2,3,4}
            need = [3, 3, 3, 3]
            ok = True
            for nbrs in pick:
                for u in nbrs:
                    need[u - 1] -= 1
                    if need[u - 1] < 0:
                        ok = False
                        break
                if not ok:
                    break
            if not ok or sum(need) % 2 != 0:
                continue
            # Enumerate all simple graphs on {1,2,3,4} with degree sequence `need`
            for mask1 in range(1 << 6):
                deg1 = [0, 0, 0, 0]
                for idx, (u, v) in enumerate(sub4_edges):
                    if (mask1 >> idx) & 1:
                        deg1[u] += 1
                        deg1[v] += 1
                if deg1 != need:
                    continue
                adj = [0] * n
                # 0 -- {1,2,3,4}
                for u in range(1, 5):
                    adj[0] |= 1 << u
                    adj[u] |= 1 << 0
                # sub4 on {5,6,7,8}
                for i in range(4):
                    for j in range(i + 1, 4):
                        if (sub4[i] >> j) & 1:
                            adj[5 + i] |= 1 << (5 + j)
                            adj[5 + j] |= 1 << (5 + i)
                # cross edges
                for i, nbrs in enumerate(pick):
                    for u in nbrs:
                        adj[5 + i] |= 1 << u
                        adj[u] |= 1 << (5 + i)
                # internal on {1,2,3,4}
                for idx, (u, v) in enumerate(sub4_edges):
                    if (mask1 >> idx) & 1:
                        adj[1 + u] |= 1 << (1 + v)
                        adj[1 + v] |= 1 << (1 + u)
                assert all(x.bit_count() == 4 for x in adj)
                total_graphs += 1
                assert max_matching(adj) == 4
                t = count_triangles(adj)
                if t < min_tri:
                    min_tri = t
                    min_graphs = [adj]
                elif t == min_tri:
                    min_graphs.append(adj)

    assert min_tri == 2
    assert len(min_graphs) > 0
    for g in min_graphs:
        assert is_isomorphic(g, h1)
    print(
        f"chung_frankl k=5 (4-regular on 9): checked={total_graphs} "
        f"min_triangles={min_tri} achievers_checked={len(min_graphs)} unique_H1=True"
    )


def check_circulant_j():
    """Verify the circulant construction of J in README.md for 2 <= q <= 25, 1 <= b <= q-1."""
    cases = 0
    for q in range(2, 26):
        for b in range(1, q):
            edges = set()
            for dist in range(1, (b - 1) // 2 + 1):
                for u in range(q):
                    v = (u + dist) % q
                    assert u != v
                    e = (u, v) if u < v else (v, u)
                    assert e not in edges
                    edges.add(e)
            if (b - 1) % 2 == 1:
                step = q // 2
                # Build a matching of size floor(q/2) at distance step
                if q % 2 == 0:
                    match = [(u, u + step) for u in range(step)]
                else:
                    # Distance (q-1)/2 forms a single cycle; take alternating edges along it
                    cur = 0
                    cycle_verts = []
                    for _ in range(q):
                        cycle_verts.append(cur)
                        cur = (cur + step) % q
                    assert len(set(cycle_verts)) == q
                    match = [
                        tuple(sorted((cycle_verts[2 * i], cycle_verts[2 * i + 1])))
                        for i in range(q // 2)
                    ]
                assert len(match) == q // 2
                used_v = set()
                for u, v in match:
                    assert u not in used_v and v not in used_v
                    used_v.add(u)
                    used_v.add(v)
                    assert (u, v) not in edges
                    edges.add((u, v))
            deg = [0] * q
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            assert max(deg) <= b - 1
            assert len(edges) == (q * (b - 1)) // 2
            c = ceil(q * (q - b) / 2)
            assert comb(q, 2) - len(edges) == c
            deficit_sum = sum((b - 1) - x for x in deg)
            assert deficit_sum in (0, 1)
            # Every absent pair has an endpoint of degree b-1
            for u in range(q):
                for v in range(u + 1, q):
                    if (u, v) not in edges:
                        assert deg[u] == b - 1 or deg[v] == b - 1
            cases += 1
    print(f"circulant_J (2<=q<=25): cases={cases} all_passed=True")


def check_cores_and_tie():
    """Check H_1, H_2 parameters, allowed traces I(H), and tie-breaker sign."""
    for k in (3, 5, 7, 9):
        d = k - 1
        l = d // 2
        M = k * (k - 1)
        m = M - l
        h1 = build_h1(k)
        h2 = build_h2(k)
        assert sum(x.bit_count() for x in h1) // 2 == m
        assert sum(x.bit_count() for x in h2) // 2 == M
        t1 = count_triangles(h1)
        assert t1 == l * (l - 1)
        s3_h1 = (2 * d + 1) * comb(d, 2) - 2 * t1
        s3_h2 = 2 * comb(k, 3)
        tie_coeff = m + s3_h1 - s3_h2
        assert tie_coeff == (16 * l**3 + 8 * l) // 3 > 0
        assert s3_h1 > s3_h2

        if k in (3, 5):
            # Direct subset enumeration of I(H_1) and I(H_2)
            def trace_counts(adj):
                nv = len(adj)
                cnt = Counter()
                for mask in range(1, 1 << nv):
                    ok = True
                    mm = mask
                    while mm:
                        bit = mm & -mm
                        v = bit.bit_length() - 1
                        if (adj[v] & mask) == 0:
                            ok = False
                            break
                        mm ^= bit
                    if ok:
                        cnt[mask.bit_count()] += 1
                return cnt

            c1 = trace_counts(h1)
            c2 = trace_counts(h2)
            assert c1[1] == 0 and c1[2] == m and c1[3] == s3_h1
            assert c2[1] == 0 and c2[2] == M and c2[3] == s3_h2

            def f_val(cnt, nv, N, r):
                return sum(num * comb(N - nv, r - sz) for sz, num in cnt.items() if r >= sz)

            # Check exact comparison at c = l-1, l, l+1 for r = 4, 5, 6 and large N
            N = 1000
            for r in (4, 5, 6):
                f1 = f_val(c1, len(h1), N, r)
                f2_tie = f_val(c2, len(h2), N, r) - l * comb(N - 2 * k, r - 2)
                assert f1 > f2_tie
                if l >= 2:
                    f2_win = f_val(c2, len(h2), N, r) - (l - 1) * comb(N - 2 * k, r - 2)
                    assert f2_win > f1
                f2_lose = f_val(c2, len(h2), N, r) - (l + 1) * comb(N - 2 * k, r - 2)
                assert f1 > f2_lose
    print("cores_and_tie k in {3,5,7,9} (exact I(H) for k in {3,5}): all_passed=True")


def check_r4_absorption():
    """Verify the r=4 absorption inequality binom(g,2) <= (3/4)*((N-3)/2)*d*g for N >= 9."""
    checked = 0
    for N in range(9, 41):
        for d in (2, 4, 6, 8):
            for g in range(0, (d * N) // 2 + 1):
                # Multiply by 8 to check in exact integers: 4*g*(g-1) <= 3*(N-3)*d*g
                assert 4 * g * (g - 1) <= 3 * (N - 3) * d * g
                checked += 1
    print(f"r4_absorption (9<=N<=40, d in {{2,4,6,8}}): checked={checked} all_passed=True")


def check_small_tree_embedding_witness():
    """For k=3, a=3, b=1, r=4, explicitly embed T^(4) when one forbidden W-pair edge
    missing S is added to Family 2, and verify that every isolated core trace creates a 3-star."""
    # Tree T: A = {x1, x2, x3}, y in B adjacent to x1, x2, x3 (deg 3 -> b = 1),
    # each xi has 2 additional leaves in B -> |B| = 7, |E(T)| = 9, |V(T^(4))| = 28.
    # Family 2 with q=2 (W = {w0, w1}), J = empty (b-1=0), S = V(2 K_3) = {0..5},
    # outside vertices {6..34} (N = 35, total n = 37).
    W = (100, 101)
    S1 = (0, 1, 2)
    S2 = (3, 4, 5)
    S = set(S1) | set(S2)
    extra_edge = frozenset({100, 101, 6, 7})  # absent pair {100,101}, misses S

    h2_edges = {frozenset((u, v)) for cl in (S1, S2) for u, v in combinations(cl, 2)}

    def in_family2_plus(e):
        assert len(e) == 4
        if e == extra_edge:
            return True
        ew = e & set(W)
        es = e & S
        if ew:
            if len(ew) == 2 and not es:
                return False
            return True
        if not es:
            return False
        # No isolated vertex in H_2[es]
        return all(any(frozenset((u, v)) in h2_edges for v in es if v != u) for u in es)

    # Construct explicit embedding of T^(4) using extra_edge for (y, x3):
    # y -> 100, x3 -> 101, x1 -> 0, x2 -> 3.
    # Linear 2-star at x1=0 off W: {0, 1, 8, 9} (b11=1), {0, 2, 10, 11} (b12=2)
    # Linear 2-star at x2=3 off W: {3, 4, 12, 13} (b21=4), {3, 5, 14, 15} (b22=5)
    # Edges (y, x1) and (y, x2): {100, 0, 16, 17}, {100, 3, 18, 19}
    # Edge (y, x3): extra_edge = {100, 101, 6, 7}
    # Remaining 2 leaves of x3=101: {101, 20, 21, 22}, {101, 23, 24, 25}
    tree_edges = [
        ("x1", "b11", frozenset({0, 1, 8, 9})),
        ("x1", "b12", frozenset({0, 2, 10, 11})),
        ("x2", "b21", frozenset({3, 4, 12, 13})),
        ("x2", "b22", frozenset({3, 5, 14, 15})),
        ("y", "x1", frozenset({100, 0, 16, 17})),
        ("y", "x2", frozenset({100, 3, 18, 19})),
        ("y", "x3", extra_edge),
        ("x3", "b31", frozenset({101, 20, 21, 22})),
        ("x3", "b32", frozenset({101, 23, 24, 25})),
    ]
    vmap = {
        "y": 100,
        "x3": 101,
        "x1": 0,
        "x2": 3,
        "b11": 1,
        "b12": 2,
        "b21": 4,
        "b22": 5,
        "b31": 20,
        "b32": 23,
    }
    assert len(set(vmap.values())) == 10
    used_priv = set()
    for u, v, edge in tree_edges:
        assert in_family2_plus(edge)
        assert vmap[u] in edge and vmap[v] in edge
        priv = edge - {vmap[u], vmap[v]}
        assert len(priv) == 2
        assert priv.isdisjoint(vmap.values())
        assert priv.isdisjoint(used_priv)
        used_priv |= priv
    assert len(used_priv) == 18

    # Also verify for both H_1(3) and H_2(3) that every nonempty trace I with an isolated
    # vertex immediately extends to a linear 3-star using the 2 core edges at that vertex.
    for name, adj in (("H1(3)", build_h1(3)), ("H2(3)", build_h2(3))):
        nv = len(adj)
        bad_traces = 0
        for mask in range(1, 1 << nv):
            verts = [v for v in range(nv) if (mask >> v) & 1]
            iso = [v for v in verts if (adj[v] & mask) == 0]
            if iso and len(verts) <= 4:
                bad_traces += 1
                c = iso[0]
                nbrs = [u for u in range(nv) if (adj[c] >> u) & 1]
                assert len(nbrs) == 2
                assert all(u not in verts for u in nbrs)
        assert bad_traces > 0
    print("small_tree_witness (k=3, a=3, b=1, r=4): embedded_on_extra_edge=True")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    for r in range(4, 8):
        check_arrows(r)
    check_graph_bound_k3()
    check_chung_frankl_k5()
    check_circulant_j()
    check_cores_and_tie()
    check_r4_absorption()
    check_small_tree_embedding_witness()
