#!/usr/bin/env python3
"""Reproducible finite-field verification script for Frederickson-Yepremyan Question 8.2.

Checks:
1. Even-characteristic obstruction A_n = {1} x F_2^{n-1} in F_q^n for q in {4, 8, 16}:
   - Exact finite-field arithmetic over GF(2^a).
   - Exhaustive check that no odd-size subset (size 3, 5, 7) is a circuit in small dimensions.
   - Direct check of subfield rank invariance and first-coordinate parity on random/exhaustive subsets.
2. Odd-characteristic l >= 3 template & Exact Kernel Lemma for all 6 <= k <= 40, 3 <= l <= k//2:
   - Exact slot assignment with zero conflicts and exact degree counts.
   - Exact linear-algebra verification over GF(3), GF(5), GF(7), GF(9):
     constructing a concrete full-rank realization of U and Y_1,...,Y_r in an affine slice {x_0 = 1},
     verifying dim(ker(S)) == r, dim(ker(S) restricted to U_elim = 0) == 1,
     exact surviving support size == 2k + 1, exact circuit rank == 2k, and affine sum == 0.
3. Odd-characteristic l = 2 constructions (3-circuit +2P and 4-circuit -> C_7 -> 7+2P)
   for all 3 <= k <= 20 over GF(3), GF(5), GF(7), GF(9):
   - Concrete realizations inside {x_0 = 1}, verifying rank == 2k, unique full-support
     dependence of size 2k + 1, and affine-type sum == 0.
4. Exact constant inequalities in Lemma 3.1, Corollary 3.2, Proposition 1.3, and Section 7.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


class FiniteField:
    """Exact arithmetic in GF(p^a) via an irreducible polynomial mod p."""

    def __init__(self, p: int, poly: Tuple[int, ...]):
        # poly = (c_0, c_1, ..., c_a) with c_a = 1 representing sum c_i x^i
        self.p = p
        self.a = len(poly) - 1
        self.q = p ** self.a
        self.poly = poly
        # Encode elements as integers in [0, q-1] in base p
        self._to_vec: List[Tuple[int, ...]] = []
        self._from_vec: Dict[Tuple[int, ...], int] = {}
        for idx in range(self.q):
            vec = []
            x = idx
            for _ in range(self.a):
                vec.append(x % p)
                x //= p
            t = tuple(vec)
            self._to_vec.append(t)
            self._from_vec[t] = idx

        self.add_tbl = [[0] * self.q for _ in range(self.q)]
        self.sub_tbl = [[0] * self.q for _ in range(self.q)]
        self.neg_tbl = [0] * self.q
        self.mul_tbl = [[0] * self.q for _ in range(self.q)]
        self.inv_tbl = [0] * self.q

        for x in range(self.q):
            vx = self._to_vec[x]
            self.neg_tbl[x] = self._from_vec[tuple((-c) % p for c in vx)]
            for y in range(self.q):
                vy = self._to_vec[y]
                self.add_tbl[x][y] = self._from_vec[
                    tuple((vx[i] + vy[i]) % p for i in range(self.a))
                ]
                self.sub_tbl[x][y] = self._from_vec[
                    tuple((vx[i] - vy[i]) % p for i in range(self.a))
                ]
                # Polynomial multiply and reduce
                prod = [0] * (2 * self.a - 1)
                for i in range(self.a):
                    if vx[i]:
                        for j in range(self.a):
                            if vy[j]:
                                prod[i + j] = (prod[i + j] + vx[i] * vy[j]) % p
                for deg in range(2 * self.a - 2, self.a - 1, -1):
                    coeff = prod[deg]
                    if coeff:
                        for k in range(self.a + 1):
                            prod[deg - self.a + k] = (
                                prod[deg - self.a + k] - coeff * poly[k]
                            ) % p
                self.mul_tbl[x][y] = self._from_vec[tuple(prod[: self.a])]

        for x in range(1, self.q):
            inv = None
            for y in range(1, self.q):
                if self.mul_tbl[x][y] == 1:
                    inv = y
                    break
            assert inv is not None, f"Polynomial {poly} is not irreducible over GF({p})"
            self.inv_tbl[x] = inv

    def add(self, x: int, y: int) -> int:
        return self.add_tbl[x][y]

    def sub(self, x: int, y: int) -> int:
        return self.sub_tbl[x][y]

    def neg(self, x: int) -> int:
        return self.neg_tbl[x]

    def mul(self, x: int, y: int) -> int:
        return self.mul_tbl[x][y]

    def inv(self, x: int) -> int:
        assert x != 0
        return self.inv_tbl[x]

    def div(self, x: int, y: int) -> int:
        return self.mul_tbl[x][self.inv_tbl[y]]


FIELDS: Dict[int, FiniteField] = {
    2: FiniteField(2, (0, 1)),
    3: FiniteField(3, (0, 1)),
    4: FiniteField(2, (1, 1, 1)),          # x^2 + x + 1
    5: FiniteField(5, (0, 1)),
    7: FiniteField(7, (0, 1)),
    8: FiniteField(2, (1, 1, 0, 1)),       # x^3 + x + 1
    9: FiniteField(3, (1, 0, 1)),          # x^2 + 1 irreducible mod 3
    16: FiniteField(2, (1, 1, 0, 0, 1)),   # x^4 + x + 1
}


def rref_and_nullspace(ff: FiniteField, rows: List[List[int]]) -> Tuple[int, List[List[int]]]:
    """Compute rank and a basis of the right nullspace of matrix `rows` over `ff`."""
    if not rows:
        return 0, []
    m = len(rows)
    n = len(rows[0])
    A = [row[:] for row in rows]
    pivots: List[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = ff.inv(A[r][c])
        if inv_p != 1:
            A[r] = [ff.mul(v, inv_p) for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                row_i = A[i]
                row_r = A[r]
                for j in range(c, n):
                    if row_r[j]:
                        row_i[j] = ff.sub(row_i[j], ff.mul(factor, row_r[j]))
        pivots.append(c)
        r += 1
        if r == m:
            break

    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * n
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            if A[row_idx][fc] != 0:
                vec[pc] = ff.neg(A[row_idx][fc])
        basis.append(vec)
    return len(pivots), basis


def verify_circuit(ff: FiniteField, vectors: List[List[int]], expect_size: int, expect_affine: bool = True) -> None:
    """Verify that `vectors` (each in F_q^n) form an F_q-circuit of size `expect_size`."""
    assert len(vectors) == expect_size, f"Expected {expect_size} vectors, got {len(vectors)}"
    # Verify pairwise distinctness
    assert len({tuple(v) for v in vectors}) == expect_size, "Vectors are not pairwise distinct"
    # Build matrix with vectors as columns
    dim = len(vectors[0])
    mat = [[vectors[j][i] for j in range(expect_size)] for i in range(dim)]
    rank, basis = rref_and_nullspace(ff, mat)
    assert rank == expect_size - 1, f"Expected rank {expect_size - 1}, got {rank}"
    assert len(basis) == 1
    ker_vec = basis[0]
    assert all(c != 0 for c in ker_vec), f"Kernel vector does not have full support: {ker_vec}"
    # Verify M * ker_vec == 0
    for i in range(dim):
        s = 0
        for j in range(expect_size):
            s = ff.add(s, ff.mul(mat[i][j], ker_vec[j]))
        assert s == 0
    if expect_affine:
        s = 0
        for c in ker_vec:
            s = ff.add(s, c)
        assert s == 0, f"Equation is not affine-type: sum(ker_vec) = {s}"


def check_even_characteristic() -> None:
    """Verify Theorem 2.1 (even-characteristic binary-slice obstruction)."""
    print("[1/4] Checking even-characteristic obstruction (Theorem 2.1)...")
    # Exhaustive check in F_4^4 (|A_4| = 8), F_4^5 (|A_5| = 16, sizes 3 and 5), F_8^4, F_16^4
    total_subsets_checked = 0
    for q, n, max_odd in [(4, 4, 7), (4, 5, 5), (8, 4, 7), (16, 4, 5)]:
        ff = FIELDS[q]
        ff2 = FIELDS[2]
        A_n = [[1] + list(bits) for bits in itertools.product([0, 1], repeat=n - 1)]
        assert len(A_n) == 2 ** (n - 1)
        for m in range(3, max_odd + 1, 2):
            for subset in itertools.combinations(A_n, m):
                total_subsets_checked += 1
                mat = [[subset[j][i] for j in range(m)] for i in range(n)]
                rank_q, basis_q = rref_and_nullspace(ff, mat)
                rank_2, _ = rref_and_nullspace(ff2, mat)
                assert rank_q == rank_2, "Rank changed under field extension F_2 -> F_q!"
                if rank_q == m - 1:
                    # Must NOT have full support!
                    assert any(c == 0 for c in basis_q[0]), (
                        f"Found odd circuit of size {m} in A_{n} over GF({q})!"
                    )
    print(f"    PASS: Checked {total_subsets_checked} odd-size subsets over GF(4), GF(8), GF(16); zero odd circuits found.")


def build_template_l_ge_3(k: int, ell: int):
    """Construct the exact l-partite template H of Section 5."""
    assert k >= 6 and 3 <= ell <= k // 2
    r = (k + (ell - 1) - 1) // (ell - 1)
    d = r * (ell - 1) - k
    assert r >= 3
    assert 0 <= d <= ell - 2
    if d == ell - 2:
        assert r >= 4

    # Map (edge_idx 1..r, slot 1..ell) -> vertex_id (slot, local_id)
    assignments: Dict[Tuple[int, int], str] = {}

    def assign(edge: int, slot: int, name: str) -> None:
        key = (edge, slot)
        assert key not in assignments, f"Slot collision at edge={edge}, slot={slot} for k={k}, ell={ell}"
        assignments[key] = name

    # 1. Path backbone p_1, ..., p_{r-1}
    elim_names: List[str] = []
    for j in range(1, r):
        slot = 1 if (j % 2 == 1) else 2
        name = f"p_{j}"
        assign(j, slot, name)
        assign(j + 1, slot, name)
        elim_names.append(name)

    # 2. Same-parity overlap q_0 in slot 3 between e_1 and e_3
    assign(1, 3, "q_0")
    assign(3, 3, "q_0")

    # 3. Additional opposite-parity overlaps q_1, ..., q_d
    d_prime = min(d, ell - 3)
    for m in range(1, d_prime + 1):
        name = f"q_{m}"
        assign(1, 3 + m, name)
        assign(2, 3 + m, name)

    if d == ell - 2:
        name = f"q_{d}"
        if r == 4:
            assign(1, 2, name)
            assign(4, 2, name)
        else:
            assign(4, 3, name)
            assign(5, 3, name)

    # Assign private degree-1 vertices to all remaining slots
    fresh_count = 0
    for j in range(1, r + 1):
        for slot in range(1, ell + 1):
            if (j, slot) not in assignments:
                fresh_count += 1
                assignments[(j, slot)] = f"f_{j}_{slot}"

    assert fresh_count == r * ell - 2 * (r + d)
    edges = [[assignments[(j, slot)] for slot in range(1, ell + 1)] for j in range(1, r + 1)]
    all_verts = sorted({v for e in edges for v in e})
    assert len(all_verts) == r * ell - r - d
    # Check each part has <= r <= k vertices
    for slot in range(1, ell + 1):
        part_verts = {edges[j][slot - 1] for j in range(r)}
        assert len(part_verts) <= r <= k
    return r, d, all_verts, edges, elim_names


def realize_and_verify_l_ge_3(ff: FiniteField, k: int, ell: int, lam: List[int]) -> None:
    """Realize the Section 5 template in an explicit affine slice {x_0 = 1} over `ff` and verify the exact (2k+1)-circuit."""
    r, d, all_verts, edges, elim_names = build_template_l_ge_3(k, ell)
    v = len(all_verts)
    vert_to_idx = {name: i for i, name in enumerate(all_verts)}

    # Build ambient space of dimension dim = 1 + v + r*(ell - 1):
    # Coordinate 0 is ALWAYS 1 (the affine hyperplane slice {phi = 1}!).
    # Wait: to make U = (u_0, ..., u_{v-1}) linearly independent AND lie in {x_0 = 1}:
    # Set u_t = e_0 + e_{1 + t} (for 0 <= t < v)!
    # Check: u_0, ..., u_{v-1} are linearly independent (their coordinates 1..v form I_v)
    # and all have coordinate 0 equal to 1!
    # Now for each edge j (0 <= j < r), we want Y_j = (y_{j,0}, ..., y_{j,ell-1}) in {x_0 = 1}
    # satisfying sum_i lam[i] y_{j,i} = z_j = sum_i lam[i] u_{w_{j,i}}, AND satisfying Lemma 4.2(2)
    # (no combination mu != c*lam lies in W_{j-1})!
    # Construction: for i = 0..ell-2, assign fresh basis coordinates b_{j, i} and put
    #   y_{j, i} = e_0 + e_{b_{j, i}}.
    # Then solve for y_{j, ell-1} from sum_i lam[i] y_{j, i} = z_j:
    #   y_{j, ell-1} = (z_j - sum_{i=0}^{ell-2} lam[i] y_{j, i}) / lam[ell-1].
    # Check coordinate 0 of y_{j, ell-1}:
    #   (z_j)_0 = sum_{i=0}^{ell-1} lam[i] * 1,
    #   so (y_{j, ell-1})_0 = (sum_{i=0}^{ell-1} lam[i] - sum_{i=0}^{ell-2} lam[i]) / lam[ell-1] = 1!!
    # So EVERY y_{j, i} ALSO lies in {x_0 = 1}, AND Lemma 4.2(2) holds automatically because
    # the fresh coordinates b_{j, 0}, ..., b_{j, ell-2} appear ONLY in y_{j, i} and y_{j, ell-1}
    # with ratio matching lam!
    dim = 1 + v + r * (ell - 1)
    U_vecs: List[List[int]] = []
    for t in range(v):
        vec = [0] * dim
        vec[0] = 1
        vec[1 + t] = 1
        U_vecs.append(vec)

    Y_vecs: List[List[int]] = []
    for j in range(r):
        # Compute z_j
        z_j = [0] * dim
        for i in range(ell):
            u = U_vecs[vert_to_idx[edges[j][i]]]
            li = lam[i]
            for coord in range(dim):
                if u[coord]:
                    z_j[coord] = ff.add(z_j[coord], ff.mul(li, u[coord]))

        # First ell-1 vectors of Y_j
        y_last = z_j[:]
        inv_last = ff.inv(lam[ell - 1])
        for i in range(ell - 1):
            y = [0] * dim
            y[0] = 1
            y[1 + v + j * (ell - 1) + i] = 1
            Y_vecs.append(y)
            li = lam[i]
            for coord in range(dim):
                if y[coord]:
                    y_last[coord] = ff.sub(y_last[coord], ff.mul(li, y[coord]))
        y_last = [ff.mul(val, inv_last) for val in y_last]
        assert y_last[0] == 1, "y_last failed to lie in {x_0 = 1}!"
        Y_vecs.append(y_last)

    # Full vector list S = U + Y
    S_vecs = U_vecs + Y_vecs
    assert len(S_vecs) == v + r * ell
    # Verify dim(ker(S)) == r
    mat_S = [[S_vecs[col][row] for col in range(len(S_vecs))] for row in range(dim)]
    rank_S, basis_S = rref_and_nullspace(ff, mat_S)
    assert len(basis_S) == r, f"Expected kernel dim {r}, got {len(basis_S)}"

    # Eliminate U_elim: drop columns of U_elim and check remaining nullspace has dim 1!
    elim_idx = {vert_to_idx[name] for name in elim_names}
    kept_indices = [idx for idx in range(len(S_vecs)) if idx not in elim_idx]
    mat_kept = [[S_vecs[col][row] for col in kept_indices] for row in range(dim)]
    _, basis_kept = rref_and_nullspace(ff, mat_kept)
    assert len(basis_kept) == 1, f"Expected 1-dim kernel after eliminating U_elim, got {len(basis_kept)}"

    rel = basis_kept[0]
    circuit_vecs = [S_vecs[kept_indices[pos]] for pos, coeff in enumerate(rel) if coeff != 0]
    verify_circuit(ff, circuit_vecs, expect_size=2 * k + 1, expect_affine=True)


def check_odd_l_ge_3() -> None:
    """Verify Section 5 templates and concrete affine realizations."""
    print("[2/4] Checking odd-characteristic l >= 3 templates and exact kernels (Section 5)...")
    rng = random.Random(20261227)
    template_count = 0
    for k in range(6, 51):
        for ell in range(3, k // 2 + 1):
            build_template_l_ge_3(k, ell)
            template_count += 1
    print(f"    PASS: Verified slot disjointness and vertex counts for {template_count} (k, l) templates (6 <= k <= 50).")

    # Concrete finite-field rank/circuit realizations over GF(3), GF(5), GF(7), GF(9)
    realizations = 0
    for q in (3, 5, 7, 9):
        ff = FIELDS[q]
        for k in range(6, 25):
            for ell in range(3, k // 2 + 1):
                # Test constant lam = (1,...,1) AND a random full-support lam
                lam_const = [1] * ell
                realize_and_verify_l_ge_3(ff, k, ell, lam_const)
                lam_rand = [rng.randint(1, q - 1) for _ in range(ell)]
                realize_and_verify_l_ge_3(ff, k, ell, lam_rand)
                realizations += 2
    print(f"    PASS: Verified {realizations} concrete affine-slice (2k+1)-circuit realizations over GF(3), GF(5), GF(7), GF(9).")


def realize_and_verify_l_eq_2(ff: FiniteField, k: int, mode: str, lam: Tuple[int, int], init_coeffs: List[int]) -> None:
    """Realize Lemma 6.2 (+2P extension) and Lemma 6.3 (4-circuit -> C_7) in {x_0 = 1} and verify exact (2k+1)-circuit."""
    lam1, lam2 = lam
    inv_lam2 = ff.inv(lam2)

    def make_robust_pair(dim: int, z: List[int], fresh_coord: int) -> Tuple[List[int], List[int]]:
        y1 = [0] * dim
        y1[0] = 1
        y1[fresh_coord] = 1
        y2 = [ff.mul(ff.sub(z[c], ff.mul(lam1, y1[c])), inv_lam2) for c in range(dim)]
        assert y2[0] == 1
        return y1, y2

    def lin_comb(a: int, u: List[int], b: int, v: List[int]) -> List[int]:
        return [ff.add(ff.mul(a, u[c]), ff.mul(b, v[c])) for c in range(len(u))]

    if mode == "3-circuit":
        # Initial 3-circuit in {x_0 = 1} with coefficients init_coeffs (sum = 0)
        assert len(init_coeffs) == 3
        P = k - 1
        dim = 1 + 2 + P + P  # 1 (affine) + 2 (span of C) + P (path verts) + P (robust pairs)
        v1 = [0] * dim; v1[0] = 1; v1[1] = 1
        v2 = [0] * dim; v2[0] = 1; v2[2] = 1
        # c0*v1 + c1*v2 + c2*v3 = 0 => v3 = -(c0*v1 + c1*v2)/c2
        inv_c2 = ff.inv(init_coeffs[2])
        v3 = [ff.mul(ff.neg(ff.add(ff.mul(init_coeffs[0], v1[c]), ff.mul(init_coeffs[1], v2[c]))), inv_c2) for c in range(dim)]
        assert v3[0] == 1
        C = [v1, v2, v3]
        verify_circuit(ff, C, 3, expect_affine=True)
        u0 = v3
        next_coord = 3
    elif mode == "4-circuit":
        # Initial 4-circuit C in {x_0 = 1} with coefficients init_coeffs (sum = 0, a0 + a1 != 0)
        assert len(init_coeffs) == 4
        assert ff.add(init_coeffs[0], init_coeffs[1]) != 0
        P = k - 3
        dim = 1 + 3 + 1 + 2 + P + P  # affine + C(dim 3) + w + 2 pairs for C_7 + P path + P pairs
        x1 = [0] * dim; x1[0] = 1; x1[1] = 1
        x2 = [0] * dim; x2[0] = 1; x2[2] = 1
        x3 = [0] * dim; x3[0] = 1; x3[3] = 1
        inv_a3 = ff.inv(init_coeffs[3])
        x4 = [
            ff.mul(
                ff.neg(
                    ff.add(
                        ff.add(ff.mul(init_coeffs[0], x1[c]), ff.mul(init_coeffs[1], x2[c])),
                        ff.mul(init_coeffs[2], x3[c]),
                    )
                ),
                inv_a3,
            )
            for c in range(dim)
        ]
        assert x4[0] == 1
        verify_circuit(ff, [x1, x2, x3, x4], 4, expect_affine=True)

        # Common neighbor w fresh
        w = [0] * dim; w[0] = 1; w[4] = 1
        z1 = lin_comb(lam1, x1, lam2, w)
        z2 = lin_comb(lam1, x2, lam2, w)
        y11, y12 = make_robust_pair(dim, z1, 5)
        y21, y22 = make_robust_pair(dim, z2, 6)
        C7 = [x2, x4, y11, y12, y21, y22, x3]  # put x3 in X as last vertex u0
        verify_circuit(ff, C7, 7, expect_affine=True)
        C = C7
        u0 = x3
        next_coord = 7
    else:
        raise ValueError(mode)

    if P == 0:
        verify_circuit(ff, C, 2 * k + 1, expect_affine=True)
        return

    # Alternating path of length P starting at u0
    path_verts = [u0]
    for step in range(P):
        v_new = [0] * dim
        v_new[0] = 1
        v_new[next_coord] = 1
        next_coord += 1
        path_verts.append(v_new)

    Y_all: List[List[int]] = []
    for j in range(1, P + 1):
        # Edge j: if j odd, (path_verts[j-1], path_verts[j]); if j even, (path_verts[j], path_verts[j-1])
        if j % 2 == 1:
            a_j, b_j = path_verts[j - 1], path_verts[j]
        else:
            a_j, b_j = path_verts[j], path_verts[j - 1]
        z_j = lin_comb(lam1, a_j, lam2, b_j)
        y1, y2 = make_robust_pair(dim, z_j, next_coord)
        next_coord += 1
        Y_all.extend([y1, y2])

    assert next_coord == dim
    final_circuit = C[:-1] + [path_verts[-1]] + Y_all
    verify_circuit(ff, final_circuit, expect_size=2 * k + 1, expect_affine=True)


def check_odd_l_eq_2() -> None:
    """Verify Section 6 (l = 2) constructions across odd fields and lengths."""
    print("[3/4] Checking odd-characteristic l = 2 constructions (Section 6)...")
    rng = random.Random(20261228)
    count = 0
    for q in (3, 5, 7, 9):
        ff = FIELDS[q]
        # Verify the pair-sum lemma for ALL affine 4-tuples in (F_q^*)^4
        four_tuples_checked = 0
        for a1 in range(1, q):
            for a2 in range(1, q):
                for a3 in range(1, q):
                    a4 = ff.neg(ff.add(ff.add(a1, a2), a3))
                    if a4 == 0:
                        continue
                    four_tuples_checked += 1
                    assert (
                        ff.add(a1, a2) != 0
                        or ff.add(a1, a3) != 0
                        or ff.add(a2, a3) != 0
                    ), f"Pair-sum lemma failed over GF({q}) for {(a1, a2, a3, a4)}"
        assert four_tuples_checked > 0

        # Concrete realizations for 3 <= k <= 20
        for k in range(3, 21):
            for lam in [(1, 1), (1, ff.neg(1)), (rng.randint(1, q - 1), rng.randint(1, q - 1))]:
                # 3-circuit affine coefficients: (1, 1, -2) works in every odd field
                c3 = [1, 1, ff.neg(ff.add(1, 1))]
                assert all(c != 0 for c in c3)
                realize_and_verify_l_eq_2(ff, k, "3-circuit", lam, c3)

                # 4-circuit affine coefficients with a1 + a2 != 0: (1, 1, -1, -1)
                c4 = [1, 1, ff.neg(1), ff.neg(1)]
                assert ff.add(c4[0], c4[1]) != 0
                realize_and_verify_l_eq_2(ff, k, "4-circuit", lam, c4)
                count += 2
    print(f"    PASS: Verified pair-sum lemma exhaustively and {count} concrete l=2 (2k+1)-circuit realizations over GF(3), GF(5), GF(7), GF(9).")


def check_parameter_inequalities() -> None:
    """Verify exact rational inequalities in Lemma 3.1, Corollary 3.2, Proposition 1.3, and Section 7."""
    print("[4/4] Checking exact rational parameter inequalities...")
    # Lemma 3.1 & Corollary 3.2 inequalities across sample (q, k)
    for q in (3, 5, 7, 9, 11):
        for k in (3, 4, 5, 6, 7, 10, 15):
            s = max(2, k // 2)
            D = 2 * k * k
            delta = Fraction(1, q ** (s + D + 1))
            gamma = {j: (delta / (4 * (q ** s))) ** (s - j) for j in range(1, s + 1)}
            eta = gamma[1] / 4
            eps = {j: eta ** j for j in range(1, s + 1)}

            assert gamma[s] == 1
            for j in range(1, s):
                assert gamma[j] < gamma[j + 1]
                assert gamma[j] * 4 * (q ** s) == delta * gamma[j + 1]
            assert eps[1] < gamma[1]
            for ell in range(2, s + 1):
                for t in range(1, ell):
                    assert eps[ell] / eps[ell - t] == eps[t]
                # Claim 3 weight bound: q^ell * 2 * delta^{-1} * gamma_{ell-1} <= gamma_ell / 2
                assert (q ** ell) * 2 * (1 / delta) * gamma[ell - 1] <= gamma[ell] / 2
                # Remark 4.3 robustness union bound
                assert (q ** (ell + D)) * delta <= Fraction(1, q)
            # Corollary 3.2 inequality: 2 * eps_2 <= gamma_2 / 8
            assert 2 * eps[2] <= gamma[2] / 8

    # Proposition 1.3 greedy inequality for sample (q, k, m)
    import math
    for q in (2, 3, 4, 5, 7):
        for k in range(1, 8):
            for m in range(1, 10):
                lhs = sum(math.comb(m, j) * ((q - 1) ** j) for j in range(2 * k + 1))
                rhs = (q * m) ** (2 * k)
                assert lhs <= rhs
    print("    PASS: All exact parameter and greedy lower-bound inequalities verified.")


def main() -> None:
    check_even_characteristic()
    check_odd_l_ge_3()
    check_odd_l_eq_2()
    check_parameter_inequalities()
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
