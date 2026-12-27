#!/usr/bin/env python3
"""Independent brute-force verifier for perfect B-colorings of degrees 8, 12, and 16
on n = 2d vertices per part, establishing f(8) = 16, f(12) = 24, and f(16) = 32
(combined with the even-degree lower bound f(d) >= 2d for d >= 4 in ALIGNMENTS.md).

Each witness is specified by a d x d skew-Hadamard matrix H in {+1, -1}^{d x d}
and d pairwise disjoint permutations pi_0, ..., pi_{d-1} of {0, ..., d-1}
(a Latin square of order d). The lifted 2d x 2d bipartite graph places an edge
of color c between row (i, s) and column (pi_c(i), s * H[i][pi_c(i)]) for
i in {0..d-1} and s in {+1, -1}.

This script builds the full 2d x 2d adjacency and color tables directly and checks:
1. Simple bipartite graph on 2d + 2d vertices, d-regular on both sides.
2. Each of the d color classes is a perfect matching, pairwise edge-disjoint,
   partitioning all 2 d^2 edges.
3. Every 4-cycle in the bipartite graph is rainbow (4 distinct colors).
"""

def paley_skew_hadamard(p: int) -> list[list[int]]:
    qr = {(x * x) % p for x in range(1, p)}
    d = p + 1
    H = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for i in range(p):
        H[p][i] = 1
        H[i][p] = -1
        for j in range(p):
            if i != j:
                H[i][j] = 1 if ((j - i) % p) in qr else -1
    return H


def double_skew_hadamard_v2(H: list[list[int]]) -> list[list[int]]:
    d = len(H)
    H2 = [[0] * (2 * d) for _ in range(2 * d)]
    for i in range(d):
        for j in range(d):
            H2[i][j] = H[i][j]
            H2[i][d + j] = H[j][i]
            H2[d + i][j] = -H[i][j]
            H2[d + i][d + j] = H[j][i]
    return H2


def verify_signed_latin_witness(name: str, H: list[list[int]], perms: list[tuple[int, ...]]) -> tuple[int, int]:
    d = len(H)
    assert len(perms) == d, f"{name}: expected {d} permutations, got {len(perms)}"
    # Verify H is a {+1, -1} Hadamard matrix.
    for i in range(d):
        assert len(H[i]) == d
        for j in range(d):
            assert H[i][j] in (-1, 1)
    for i in range(d):
        for j in range(i + 1, d):
            assert sum(H[i][k] * H[j][k] for k in range(d)) == 0

    # Verify perms form a Latin square of order d.
    seen_cells = set()
    for p in perms:
        assert len(p) == d and set(p) == set(range(d))
        for i, j in enumerate(p):
            assert (i, j) not in seen_cells
            seen_cells.add((i, j))
    assert len(seen_cells) == d * d

    # Lift to the 2d x 2d bipartite graph and verify directly.
    n = 2 * d
    adj = [[0] * n for _ in range(n)]
    col = [[-1] * n for _ in range(n)]

    for c, p in enumerate(perms):
        matched_cols = set()
        for i in range(d):
            j = p[i]
            sgn = H[i][j]
            c_pos = j if sgn == 1 else j + d
            c_neg = j + d if sgn == 1 else j
            for r, cc in ((i, c_pos), (i + d, c_neg)):
                assert cc not in matched_cols, f"{name}: color {c} not a matching"
                matched_cols.add(cc)
                assert adj[r][cc] == 0, f"{name}: duplicate edge ({r}, {cc})"
                adj[r][cc] = 1
                col[r][cc] = c
        assert len(matched_cols) == n

    # Check d-regularity on both sides.
    assert all(sum(row) == d for row in adj)
    assert all(sum(adj[r][c] for r in range(n)) == d for c in range(n))

    # Brute-force check EVERY C4 in the bipartite graph.
    c4_count = 0
    for r1 in range(n):
        for r2 in range(r1 + 1, n):
            common = [j for j in range(n) if adj[r1][j] and adj[r2][j]]
            for a in range(len(common)):
                j1 = common[a]
                for b in range(a + 1, len(common)):
                    j2 = common[b]
                    c4_count += 1
                    colors = {col[r1][j1], col[r1][j2], col[r2][j1], col[r2][j2]}
                    assert len(colors) == 4, (
                        f"{name}: non-rainbow C4 rows ({r1},{r2}) cols ({j1},{j2}) colors {colors}"
                    )

    print(f"PASS {name}: d={d}, n={n}, edges={d*n}, colors={d}, C4s={c4_count}, non_rainbow=0")
    return d * n, c4_count


# Witness 1: d = 8, n = 16 from Paley H_8 (equivalent to unit octonions O_16).
H8 = paley_skew_hadamard(7)
PERMS_8 = [
    (0, 1, 2, 3, 4, 5, 6, 7),
    (1, 0, 4, 6, 2, 7, 3, 5),
    (2, 4, 0, 7, 1, 6, 5, 3),
    (3, 6, 7, 0, 5, 4, 1, 2),
    (4, 2, 1, 5, 0, 3, 7, 6),
    (5, 7, 6, 4, 3, 0, 2, 1),
    (6, 3, 5, 1, 7, 2, 0, 4),
    (7, 5, 3, 2, 6, 1, 4, 0),
]

# Witness 2: d = 12, n = 24 from Paley H_12 (Mathieu M_12 symmetry).
H12 = paley_skew_hadamard(11)
PERMS_12 = [
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11),
    (1, 0, 5, 7, 9, 2, 8, 3, 6, 4, 11, 10),
    (4, 3, 8, 9, 7, 11, 5, 0, 10, 1, 2, 6),
    (5, 6, 1, 10, 3, 8, 2, 9, 0, 11, 4, 7),
    (2, 11, 10, 8, 6, 1, 7, 4, 9, 3, 0, 5),
    (6, 4, 11, 2, 8, 7, 9, 10, 1, 0, 5, 3),
    (3, 8, 4, 6, 11, 10, 0, 1, 7, 5, 9, 2),
    (7, 2, 3, 1, 10, 0, 11, 5, 4, 6, 8, 9),
    (8, 10, 9, 4, 5, 3, 1, 2, 11, 7, 6, 0),
    (9, 5, 0, 11, 1, 4, 10, 6, 3, 2, 7, 8),
    (10, 7, 6, 0, 2, 9, 4, 11, 5, 8, 3, 1),
    (11, 9, 7, 5, 0, 6, 3, 8, 2, 10, 1, 4),
]

# Witness 3: d = 16, n = 32 from doubled H_8 (Hall Class IV/V skew-Hadamard H_16).
H16 = double_skew_hadamard_v2(H8)
PERMS_16 = [
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15),
    (8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7),
    (1, 0, 4, 6, 2, 15, 3, 13, 12, 14, 11, 10, 8, 7, 9, 5),
    (12, 14, 11, 10, 8, 7, 9, 5, 1, 0, 4, 6, 2, 15, 3, 13),
    (2, 4, 0, 7, 1, 14, 13, 3, 11, 15, 12, 8, 10, 6, 5, 9),
    (11, 15, 12, 8, 10, 6, 5, 9, 2, 4, 0, 7, 1, 14, 13, 3),
    (3, 6, 7, 0, 13, 12, 1, 2, 15, 11, 14, 9, 5, 4, 10, 8),
    (15, 11, 14, 9, 5, 4, 10, 8, 3, 6, 7, 0, 13, 12, 1, 2),
    (4, 2, 1, 5, 0, 3, 15, 14, 10, 13, 8, 12, 11, 9, 7, 6),
    (10, 13, 8, 12, 11, 9, 7, 6, 4, 2, 1, 5, 0, 3, 15, 14),
    (5, 7, 6, 4, 9, 11, 8, 10, 14, 12, 15, 13, 3, 0, 2, 1),
    (14, 12, 15, 13, 3, 0, 2, 1, 5, 7, 6, 4, 9, 11, 8, 10),
    (6, 3, 5, 1, 15, 2, 0, 12, 13, 10, 9, 14, 7, 8, 11, 4),
    (7, 5, 3, 2, 14, 1, 12, 0, 9, 8, 13, 15, 6, 10, 4, 11),
    (9, 8, 13, 15, 6, 10, 4, 11, 7, 5, 3, 2, 14, 1, 12, 0),
    (13, 10, 9, 14, 7, 8, 11, 4, 6, 3, 5, 1, 15, 2, 0, 12),
]

if __name__ == "__main__":
    verify_signed_latin_witness("Paley-H8 (f(8)<=16)", H8, PERMS_8)
    verify_signed_latin_witness("Paley-H12 (f(12)<=24)", H12, PERMS_12)
    verify_signed_latin_witness("Doubled-H8 (f(16)<=32)", H16, PERMS_16)
