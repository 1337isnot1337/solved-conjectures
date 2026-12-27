#!/usr/bin/env python3
"""Independent verification of finite base facts for PERSISTENCE.md.

Checks:
1. Direct monoid-level Grundy values (closing under additive sums from 4)
   agree with the banded recurrence for all small positions used in Theorem 3:
   - A_1..A_8, U(p,j) for 1<=p<=8, T(3,0), T(2,1), T(5,1), F(5,8,1),
     T(5,0), T(3,1), T(4,2), T(7..10,2).
2. Finite base layers k=2..5 (rows i<=18) for r=4 and k=3..16 (rows i<=45)
   for r=6 satisfy T(i,k) != r and exact Type-U parity balance D in {0, -1}.
3. Direct verification of the Theorem 4 traveling-wave recurrence for k=0..10.
"""
from functools import lru_cache


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def monoid_grundy(gens):
    """Exact Sprague-Grundy value of a finite-gap Sylver Coinage position
    containing 4 and at least one odd coin, omitting move 1."""
    # Represent a monoid containing 4 by the tuple of minimal representatives
    # in residue classes (1 mod 4, 2 mod 4, 3 mod 4), normalized by sum closure.
    def normalize(r1, r2, r3):
        changed = True
        while changed:
            changed = False
            if r1 is not None:
                if r2 is None or 2 * r1 < r2:
                    r2 = 2 * r1
                    changed = True
                if r2 is not None and (r3 is None or r1 + r2 < r3):
                    r3 = r1 + r2
                    changed = True
            if r3 is not None:
                if r2 is None or 2 * r3 < r2:
                    r2 = 2 * r3
                    changed = True
                if r2 is not None and (r1 is None or r3 + r2 < r1):
                    r1 = r3 + r2
                    changed = True
        return (r1, r2, r3)

    @lru_cache(maxsize=None)
    def G(state):
        r1, r2, r3 = state
        opts = set()
        # Legal moves >= 2 not in monoid
        for m in range(5, r1, 4):
            opts.add(G(normalize(m, r2, r3)))
        for m in range(2, r2, 4):
            opts.add(G(normalize(r1, m, r3)))
        for m in range(3, r3, 4):
            opts.add(G(normalize(r1, r2, m)))
        v = 0
        while v in opts:
            v += 1
        return v

    r1 = r2 = r3 = None
    for g in gens:
        if g % 4 == 1:
            r1 = g if r1 is None else min(r1, g)
        elif g % 4 == 2:
            r2 = g if r2 is None else min(r2, g)
        elif g % 4 == 3:
            r3 = g if r3 is None else min(r3, g)
    return G(normalize(r1, r2, r3))


def compute_layers(K, U):
    N = U + 2 * K + 12
    H = (N + 4) // 2
    prev = [[set() for _ in range(H)] for _ in range(H)]
    G = [[0] * H for _ in range(H)]
    layers = []
    for k in range(K + 1):
        above = [set() for _ in range(H)]
        for x in range(H):
            i = 2 * x + 1
            left = set()
            for y in range(H):
                j = 2 * y + 2
                h = i if i < j else j
                if i > j + 2 * k + 3:
                    r = G[x - 1][y]
                elif j > i + 2 * k + 3:
                    r = G[x][y - 1]
                elif k > h:
                    r = G[x][y]
                else:
                    bl = above[y] | prev[x][y] | left
                    bl.add(h)
                    bl.add(1 if i == 1 else 2)
                    r = 0
                    while r in bl:
                        r += 1
                G[x][y] = r
                above[y].add(r)
                prev[x][y].add(r)
                left.add(r)
        layers.append([row[:] for row in G])
    return layers


def get_cell(layers, k, i, j):
    if i % 2 == 0:
        i, j = j, i
    return layers[k][(i - 1) // 2][(j - 2) // 2]


def get_T(layers, k, i):
    return get_cell(layers, k, i, i + 2 * min(k, i) + 3)


def main():
    K = 16
    U = 80
    layers = compute_layers(K, U)
    H = len(layers[0])
    check(45 + 2 * K + 1 <= 2 * H, "Grid too small for all partner lookups")

    # 1. Cross-check banded recurrence against direct monoid Grundy values
    a = lambda i: 2 * i + 3
    b = lambda k: 4 * k + 6

    expected_A = {1: 3, 2: 5, 3: 8, 4: 9, 5: 14, 6: 16, 7: 16, 8: 21}
    for p, val in expected_A.items():
        gm = monoid_grundy([4, a(p)])
        gr = get_T(layers, K, p)
        check(gm == val == gr, f"A_{p}: monoid={gm}, rec={gr}, exp={val}")

    # Verify U(p, j) for 1 <= p <= 8 and all non-redundant opposite-parity j <= 3p+1
    u_count = 0
    for p in range(1, 9):
        for j in range(1, 3 * p + 2):
            if (j - p) % 2 == 0:
                continue
            gm = monoid_grundy([4, a(p), a(j)])
            gr = get_cell(layers, K, p, j)
            check(gm == gr, f"U({p},{j}): monoid={gm}, rec={gr}")
            u_count += 1
            if p <= 4:
                check(gm != 4, f"Unexpected U({p},{j}) == 4")
            if p == 5:
                check(gm != 3, f"Unexpected U(5,{j}) == 3")
            if p in (1, 2, 3, 5, 6):
                check(gm != 6, f"Unexpected U({p},{j}) == 6")
            if p == 4:
                check((gm == 6) == (j == 9), f"U(4,{j}) = {gm}")
            if p == 7:
                check((gm == 5) == (j == 16), f"U(7,{j}) = {gm}")
            if p == 8:
                check(gm != 5, f"Unexpected U(8,{j}) == 5")

    # Cross-check specific T(i, t) and F(5, 8, 1) values
    checks_T = [
        (3, 0, 4), (2, 1, 4), (5, 1, 7),
        (5, 0, 6), (3, 1, 6), (4, 2, 6),
        (7, 2, 10), (8, 2, 13), (9, 2, 12), (10, 2, 12),
    ]
    for i, t, val in checks_T:
        gm = monoid_grundy([4, a(i), b(t)])
        gr = get_T(layers, t, i)
        check(gm == val == gr, f"T({i},{t}): monoid={gm}, rec={gr}, exp={val}")

    gm581 = monoid_grundy([4, a(5), a(8), b(1)])
    gr581 = get_cell(layers, 1, 5, 8)
    check(gm581 == 0 == gr581, f"F(5,8,1): monoid={gm581}, rec={gr581}")

    # 2. Verify finite base layers for r=4 (k=2..5, rows i<=18) and r=6 (k=3..16, rows i<=45)
    # Also cross-check T(i, k) for k=2..5, i<=18 via direct monoid Grundy
    for k in range(2, 6):
        for i in range(1, 19):
            t_rec = get_T(layers, k, i)
            check(t_rec != 4, f"Hit T({i},{k}) == 4")
            check(monoid_grundy([4, a(i), b(k)]) == t_rec, f"Monoid mismatch T({i},{k})")
        uo, ue = [], []
        for p in range(1, 19):
            w = 2 * min(p, k) + 1
            has_partner = any(
                get_cell(layers, k, p, j) == 4
                for j in range(max(1, p - w), p + w + 1)
                if (j - p) % 2 and abs(p - j) <= 2 * min(p, j, k) + 1
            )
            if not has_partner:
                (uo if p % 2 else ue).append(p)
        D = len(ue) - len(uo)
        check(D in (0, -1), f"r=4 k={k}: unexpected D={D} (uo={uo}, ue={ue})")
        check(all(p <= 4 for p in uo + ue), f"r=4 k={k}: late Type-U {uo}, {ue}")

    for k in range(3, 17):
        for i in range(1, 46):
            t_rec = get_T(layers, k, i)
            check(t_rec != 6, f"Hit T({i},{k}) == 6")
        uo, ue = [], []
        for p in range(1, 46):
            w = 2 * min(p, k) + 1
            has_partner = any(
                get_cell(layers, k, p, j) == 6
                for j in range(max(1, p - w), p + w + 1)
                if (j - p) % 2 and abs(p - j) <= 2 * min(p, j, k) + 1
            )
            if not has_partner:
                (uo if p % 2 else ue).append(p)
        D = len(ue) - len(uo)
        check(D in (0, -1), f"r=6 k={k}: unexpected D={D} (uo={uo}, ue={ue})")
        check(all(p <= 6 for p in uo + ue), f"r=6 k={k}: late Type-U {uo}, {ue}")

    # Independent monoid check for k=3..6, i<=15
    for k in range(3, 7):
        for i in range(1, 16):
            check(monoid_grundy([4, a(i), b(k)]) == get_T(layers, k, i), f"Monoid mismatch T({i},{k})")

    # 3. Verify Theorem 4 traveling wave recurrence for k=0..10, c=1,2
    for k in range(11):
        for c in (1, 2):
            I0 = c + 3 * k + 6
            T = {}
            F = {}
            pre_end = I0 - 2 * k - 3
            for p in range(1, pre_end + 1):
                T[p] = min(p - 1, k + 3)
            for p in range(I0 - 2 * k - 2, I0):
                T[p] = p - c
                for q in range(p + 1, p + 2 * k + 2, 2):
                    val = (p + q - 1) // 2 - c - (k + 1)
                    F[(p, q)] = F[(q, p)] = val
            for i in range(I0, I0 + 40):
                for j in range(i + 1, i + 2 * k + 2, 2):
                    opts = {i, 2}
                    for jp in range(1, j, 2 if j % 2 else 1):
                        if (jp - i) % 2 == 0:
                            continue
                        if jp <= i - 2 * k - 3:
                            opts.add(T[jp])
                        else:
                            opts.add(F[(i, jp)])
                    for h in range(1, i):
                        if (h - i) % 2 != 0:
                            continue
                        if h <= j - 2 * k - 3:
                            opts.add(T[h])
                        else:
                            opts.add(F[(h, j)])
                    v = 0
                    while v in opts:
                        v += 1
                    exp = (i + j - 1) // 2 - c - (k + 1)
                    check(v == exp, f"Wave F({i},{j}) k={k} c={c}: got {v}, exp {exp}")
                    F[(i, j)] = F[(j, i)] = v
                opts = {i, 2}
                for h in range(1, i):
                    if (h - i) % 2 == 0:
                        opts.add(T[h])
                for jp in range(1, i + 2 * k + 2):
                    if (jp - i) % 2 == 0:
                        continue
                    if jp <= i - 2 * k - 3:
                        opts.add(T[jp])
                    else:
                        opts.add(F[(i, jp)])
                v = 0
                while v in opts:
                    v += 1
                check(v == i - c, f"Wave T({i}) k={k} c={c}: got {v}, exp {i - c}")
                T[i] = v

    print(
        f"PASS: verified {len(expected_A)} A_p values, {u_count} U(p,j) values, "
        f"{len(checks_T)+1} specific T/F values against direct monoid Grundy, "
        f"base cuts for r=4 (k=2..5, i<=18) and r=6 (k=3..16, i<=45), "
        f"and Theorem 4 traveling wave for k=0..10 (c=1,2, 40 rows each)."
    )


if __name__ == "__main__":
    main()
