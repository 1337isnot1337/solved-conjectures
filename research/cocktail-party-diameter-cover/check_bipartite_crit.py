#!/usr/bin/env python3
"""Deterministic verification of the four finite witnesses and small-order
checks accompanying BIPARTITE-CRIT.md (partial results on EMMP Conjecture 1.4,
tracking issue #3185).
"""


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def complement_cocktail(n, adjR):
    check(n % 2 == 0 and n >= 6, f"invalid n={n}")
    adjB = [0] * n
    for u in range(n):
        check((adjR[u] & (1 << u)) == 0, f"self-loop at {u}")
        check((adjR[u] & (1 << (u ^ 1))) == 0, f"clone edge at {u}")
        for v in range(n):
            if u == v or (u ^ 1) == v:
                continue
            r_uv = (adjR[u] >> v) & 1
            r_vu = (adjR[v] >> u) & 1
            check(r_uv == r_vu, f"asymmetric red edge ({u},{v})")
            if not r_uv:
                adjB[u] |= (1 << v)
    return adjB


def critical_edges(n, adj):
    res = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] & (1 << v)) == 0 and (adj[u] & adj[v]) == 0:
                res.append((u, v))
    return res


def check_prop41(n, adjR, adjB):
    for p in range(0, n, 2):
        u, v = p, p + 1
        if not ((adjR[u] & adjR[v]) and (adjB[u] & adjB[v]) and
                (adjR[u] & adjB[v]) and (adjB[u] & adjR[v])):
            return False
    return True


def check_prop42_orientation(n, adjR, adjB):
    # Checks EMMP 4.2 & edge-color orientation part of 4.3 (without d(u',v') == 2)
    for u, v in critical_edges(n, adjR):
        if (u ^ 1) == v:
            return False
        if not (adjR[u ^ 1] & (1 << v)):
            return False
        if not (adjR[u] & (1 << (v ^ 1))):
            return False
        if not (adjB[u ^ 1] & (1 << (v ^ 1))):
            return False
    for u, v in critical_edges(n, adjB):
        if (u ^ 1) == v:
            return False
        if not (adjB[u ^ 1] & (1 << v)):
            return False
        if not (adjB[u] & (1 << (v ^ 1))):
            return False
        if not (adjR[u ^ 1] & (1 << (v ^ 1))):
            return False
    return True


def check_prop42_43(n, adjR, adjB):
    if not check_prop42_orientation(n, adjR, adjB):
        return False
    for u, v in critical_edges(n, adjR):
        if (adjR[u ^ 1] & adjR[v ^ 1]) == 0:
            return False
    for u, v in critical_edges(n, adjB):
        if (adjB[u ^ 1] & adjB[v ^ 1]) == 0:
            return False
    return True


def induced_diameter(n, adj, mask):
    verts = [u for u in range(n) if (mask >> u) & 1]
    if len(verts) <= 1:
        return 0
    max_d = 0
    for s in verts:
        visited = 1 << s
        frontier = 1 << s
        dist = 0
        while frontier:
            nxt = 0
            rem = frontier
            while rem:
                lb = rem & -rem
                u = lb.bit_length() - 1
                rem ^= lb
                nxt |= (adj[u] & mask) & ~visited
            if nxt:
                dist += 1
                visited |= nxt
            frontier = nxt
        if visited != mask:
            return 10**9  # disconnected
        if dist > max_d:
            max_d = dist
    return max_d


def is_diam2(n, adj, mask):
    rem = mask
    while rem:
        lb = rem & -rem
        u = lb.bit_length() - 1
        rem ^= lb
        need = rem & ~adj[u]
        while need:
            lb2 = need & -need
            v = lb2.bit_length() - 1
            need ^= lb2
            if (adj[u] & adj[v] & mask) == 0:
                return False
    return True


def exact_cover_counts(n, adjR, adjB):
    M = 1 << n
    FULL = M - 1
    isR = [1 if is_diam2(n, adjR, m) else 0 for m in range(M)]
    isB = [1 if is_diam2(n, adjB, m) else 0 for m in range(M)]
    cntR = isR[:]
    cntB = isB[:]
    for bit in range(n):
        step = 1 << bit
        for base in range(0, M, step << 1):
            for idx in range(base, base + step):
                cntR[idx] += cntR[idx + step]
                cntB[idx] += cntB[idx + step]
    rb = sum(cntB[FULL ^ m] for m in range(M) if isR[m])
    rr = sum(cntR[FULL ^ m] for m in range(M) if isR[m])
    bb = sum(cntB[FULL ^ m] for m in range(M) if isB[m])
    return rb, rr, bb, sum(isR), sum(isB)


def max_2reachable_size(n, adj):
    crit = critical_edges(n, adj)
    bad = [0] * n
    for u, v in crit:
        bad[u] |= (1 << v)
        bad[v] |= (1 << u)
    best = 0
    for m in range(1 << n):
        ok = True
        rem = m
        while rem:
            lb = rem & -rem
            u = lb.bit_length() - 1
            rem ^= lb
            if bad[u] & m:
                ok = False
                break
        if ok:
            pc = m.bit_count()
            if pc > best:
                best = pc
    return best


def verify_witness1_G5_tight():
    # Sharpness of the ceil(3n/4) bound under Proposition 0 (note: S_R(1) U S_R(4) = V)
    n = 10
    FULL = (1 << n) - 1
    adjR = [604, 680, 657, 291, 325, 74, 305, 774, 216, 135]
    adjB = complement_cocktail(n, adjR)
    check(check_prop41(n, adjR, adjB), "W1 prop41")
    check(check_prop42_43(n, adjR, adjB), "W1 prop42_43")
    cR = critical_edges(n, adjR)
    cB = critical_edges(n, adjB)
    check(cR == [(1, 4), (2, 5)], f"W1 cR={cR}")
    check(cB == [(0, 6), (3, 8)], f"W1 cB={cB}")
    P = {x for e in cR for x in e}
    Q = {x for e in cB for x in e}
    check(len(P & Q) == 0, "W1 P&Q disjoint")
    mR = max_2reachable_size(n, adjR)
    mB = max_2reachable_size(n, adjB)
    check(mR == 8 and mB == 8, f"W1 max_2reach mR={mR}, mB={mB}")
    # Also record explicitly that S_R(1) U S_R(4) = V (an elementary cover in F)
    sR1 = (1 << 1) | adjR[1]
    sR4 = (1 << 4) | adjR[4]
    check((sR1 | sR4) == FULL, "W1 expected S_R(1) U S_R(4) = V")
    print(f"[PASS] Witness 1 (G_5, n=10): full Prop 0, cR={cR}, cB={cB}, max_2reach={mR}=ceil(3n/4) (admits S_R(1) U S_R(4) = V)")


def verify_witness2_G5_C5():
    n = 10
    adjR = [852, 416, 929, 320, 577, 454, 313, 38, 111, 21]
    adjB = complement_cocktail(n, adjR)
    check(check_prop41(n, adjR, adjB), "W2 prop41")
    cR = critical_edges(n, adjR)
    cB = critical_edges(n, adjB)
    check(cR == [(1, 4), (1, 9), (3, 7), (3, 9), (4, 7)], f"W2 cR={cR}")
    check(cB == [(0, 2), (0, 6), (2, 5), (5, 8), (6, 8)], f"W2 cB={cB}")
    P = {x for e in cR for x in e}
    Q = {x for e in cB for x in e}
    check(len(P & Q) == 0 and len(P) == 5 and len(Q) == 5, "W2 disjoint C5s")
    # Explicitly verify clone-edge violation of Prop 0(3): red-critical (1, 9) has red clone edge (0, 8)
    check((1, 9) in cR and ((adjR[0] >> 8) & 1) == 1, "W2 explicit clone-edge violation on (1,9) -> (0,8) red")
    rb, rr, bb, _, _ = exact_cover_counts(n, adjR, adjB)
    check(rr == 0 and bb == 0 and rb == 494, f"W2 covers rb={rb}, rr={rr}, bb={bb}")
    print(f"[PASS] Witness 2 (G_5, n=10): Prop 0(1)-(2), E_R^crit=C_5, E_B^crit=C_5, (1,9) has red (0,8), RR={rr}, BB={bb}, RB={rb}")


def verify_witness3_G6_barrier():
    n = 12
    FULL = (1 << n) - 1
    col = {}
    def set_c(u, v, c):
        check((u ^ 1) != v, f"clone edge {(u,v)}")
        if u > v:
            u, v = v, u
        if (u, v) in col:
            check(col[(u, v)] == c, f"conflict {(u,v)}")
        col[(u, v)] = c

    # Core 8 vertices {0,2,4,6,8,9,10,11}
    set_c(0, 2, 0); set_c(1, 3, 0); set_c(0, 3, 1); set_c(1, 2, 1)
    set_c(4, 6, 1); set_c(5, 7, 1); set_c(4, 7, 0); set_c(5, 6, 0)
    set_c(0, 4, 1); set_c(2, 6, 1); set_c(0, 6, 0); set_c(2, 4, 0)
    set_c(0, 8, 1); set_c(0, 10, 1); set_c(2, 8, 0); set_c(2, 10, 0)
    set_c(2, 9, 1); set_c(2, 11, 1); set_c(0, 9, 0); set_c(0, 11, 0)
    set_c(4, 8, 0); set_c(4, 11, 0); set_c(6, 8, 1); set_c(6, 11, 1)
    set_c(6, 9, 0); set_c(6, 10, 0); set_c(4, 9, 1); set_c(4, 10, 1)
    set_c(8, 10, 0); set_c(9, 11, 0); set_c(8, 11, 1); set_c(9, 10, 1)
    for w, pat in [(1, (1, 1, 0, 0)), (3, (0, 0, 1, 1)), (5, (1, 1, 0, 0)), (7, (0, 0, 1, 1))]:
        for t, c in zip([8, 9, 10, 11], pat):
            set_c(w, t, c)
    set_c(1, 4, 1); set_c(1, 6, 0); set_c(3, 4, 1); set_c(3, 6, 1)
    set_c(0, 5, 0); set_c(2, 5, 1); set_c(0, 7, 0); set_c(2, 7, 0)
    set_c(1, 5, 1); set_c(1, 7, 0); set_c(3, 5, 0); set_c(3, 7, 1)

    adjR = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if (u ^ 1) == v:
                continue
            check((u, v) in col, f"missing {(u,v)}")
            if col[(u, v)] == 1:
                adjR[u] |= (1 << v)
                adjR[v] |= (1 << u)
    adjB = complement_cocktail(n, adjR)
    check(check_prop41(n, adjR, adjB), "W3 prop41")
    check(check_prop42_43(n, adjR, adjB), "W3 prop42_43")
    cR = critical_edges(n, adjR)
    cB = critical_edges(n, adjB)
    check(cR == [(0, 2)] and cB == [(4, 6)], f"W3 cR={cR}, cB={cB}")
    # Verify EXACT induced diameter == 3 for all four canonical sets
    d0 = induced_diameter(n, adjR, FULL ^ (1 << 0))
    d2 = induced_diameter(n, adjR, FULL ^ (1 << 2))
    d4 = induced_diameter(n, adjB, FULL ^ (1 << 4))
    d6 = induced_diameter(n, adjB, FULL ^ (1 << 6))
    check((d0, d2, d4, d6) == (3, 3, 3, 3), f"W3 canonical diameters={(d0, d2, d4, d6)}")
    # Verify explicit repair cover ({0,8}, V\{0,8})
    check(induced_diameter(n, adjR, (1 << 0) | (1 << 8)) == 1, "W3 {0,8} R-diam1")
    check(induced_diameter(n, adjR, FULL ^ ((1 << 0) | (1 << 8))) == 2, "W3 V\\{0,8} R-diam2")
    print(f"[PASS] Witness 3 (G_6, n=12): full Prop 0, canonical diameters={(d0,d2,d4,d6)}, repaired by ({{0,8}}, V\\{{0,8}})")


def verify_witness4_G4():
    # (a) 3-regular G_4 coloring satisfying Prop 0(1)-(2) and clone-orientation part of 0(3) (failing only d(u',v')=2)
    n = 8
    adjR = [168, 52, 194, 81, 74, 131, 28, 37]
    adjB = complement_cocktail(n, adjR)
    for u in range(n):
        check(adjR[u].bit_count() == 3 and adjB[u].bit_count() == 3, f"W4 3-regular at {u}")
    check(check_prop41(n, adjR, adjB), "W4 prop41")
    check(check_prop42_orientation(n, adjR, adjB), "W4 clone orientation")
    check(not check_prop42_43(n, adjR, adjB), "W4 must fail clone-distance-2")
    cR = critical_edges(n, adjR)
    cB = critical_edges(n, adjB)
    check(cR == [(4, 7), (5, 6)] and cB == [(0, 3), (1, 2)], f"W4 cR={cR}, cB={cB}")
    P = {x for e in cR for x in e}
    Q = {x for e in cB for x in e}
    check(len(P & Q) == 0, "W4 P&Q disjoint")
    rb, rr, bb, _, _ = exact_cover_counts(n, adjR, adjB)
    check(rb == 0 and rr == 36 and bb == 36, f"W4 covers rb={rb}, rr={rr}, bb={bb}")

    # (b) Exhaustive check under Aut(G_4) reduction that zero G_4 colorings satisfy full Prop 0:
    # Fix red-critical (0, 2); Prop 0(3) fixes (0,2)=B, (1,3)=B, (0,3)=R, (1,2)=R.
    # Let (x, y) be blue-critical (disjoint from {0, 2} by P&Q=0).
    # - 2 overlaps with {1, 3}: {x, y} = {1, 3}, impossible since (1, 3) is blue whereas blue-critical edges are red.
    # - 0 overlaps with {1, 3}: normalize to (4, 6); Prop 0(3) fixes (4,6)=R, (5,7)=R, (4,7)=B, (5,6)=B,
    #   and P_4^2 between {0,2} and {4,6} (up to swapping pairs (4,5)<->(6,7)) fixes (0,4)=R, (2,6)=R, (0,6)=B, (2,4)=B.
    # - 1 overlap with {1, 3}: normalize to (1, 4); Prop 0(3) fixes (1,4)=R, (0,5)=R, (1,5)=B, (0,4)=B;
    #   then (0,5)=R with red-critical (0,2) forces (2,5)=B, and (1,3)=B with blue-critical (1,4) forces (3,4)=R.
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (u ^ 1) != v]
    for name, fix in [
        ("Case A", {(0,2):0,(1,3):0,(0,3):1,(1,2):1,(4,6):1,(5,7):1,(4,7):0,(5,6):0,(0,4):1,(2,6):1,(0,6):0,(2,4):0}),
        ("Case B", {(0,2):0,(1,3):0,(0,3):1,(1,2):1,(1,4):1,(0,5):1,(1,5):0,(0,4):0,(2,5):0,(3,4):1}),
    ]:
        free = [e for e in edges if e not in fix]
        hits = 0
        for m in range(1 << len(free)):
            aR = [0] * n
            for (u, v), c in fix.items():
                if c:
                    aR[u] |= (1 << v); aR[v] |= (1 << u)
            for i, (u, v) in enumerate(free):
                if (m >> i) & 1:
                    aR[u] |= (1 << v); aR[v] |= (1 << u)
            aB = complement_cocktail(n, aR)
            if check_prop41(n, aR, aB) and check_prop42_43(n, aR, aB):
                cr = critical_edges(n, aR)
                cb = critical_edges(n, aB)
                P = {x for e in cr for x in e}
                Q = {x for e in cb for x in e}
                if cr and cb and len(P & Q) == 0:
                    hits += 1
        check(hits == 0, f"W4 {name} hits={hits}")
    print(f"[PASS] Witness 4 (G_4, n=8): 3-regular RB=0 example verified (Prop 0(1)-(2)+orient, RR={rr}, BB={bb}); exhaustive full-Prop-0 check = 0 hits")


def main():
    verify_witness1_G5_tight()
    verify_witness2_G5_C5()
    verify_witness3_G6_barrier()
    verify_witness4_G4()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
