#!/usr/bin/env python3
"""Exact rational verification of finite constructions and identities in
results/polyanskii-banach-tverberg/PROOF.md.

Uses only Python's standard library (exact Fractions, no floating point).
The finite samples use cyclic shifts for transversal partitions unless indicated.
These spot checks leave the general bounds, spanning and limits to the proof.
Checks:
  1. Theorem 3.2 (l_1 disjoint-block configurations): pairwise distinctness,
     exact diameter D = 2*binom(k-2, m-1), and zero-median lower bound
     (k-1)/(2*(k-m)) for the chosen weights and two centers.
  2. Theorem 3.4 (odd-k r=1 Jung constant of l_1): exact convex decomposition
     p = sum w_l p^(l) and leave-one-out median interval inclusion for each
     deletion in three sorted lists per m, with three test weight vectors.
  3. Theorem 3.5 (odd-k median gap inequality and greedy spread preservation):
     gap inequality on three example lists and 15 greedy steps per m.
  4. Theorem 4.1 (l_1 inter-color R_c' configurations): pairwise distinctness,
     exact intra- and inter-color distances, exact norm, support counts
     for cyclic partitions, and the ratio 1 / (2 * (1 - (s-1)*m / ((r-1)*k))) for eight (k, r) pairs.
  5. Lemma 5.1 blocks used in Theorem 5.2: zero-sum membership,
     exact pairwise distances = 1, and one sample dual inequality per (k, s).
  6. Theorem 5.3 (V_{k,r} inter-color maximizer): generator membership, exact
     inter-color diameter = 1, dual norm <= 1, evaluation = (k-1)/k on all
     points of P_a, zero sum on V_{k,r}, and explicit primal attainment of
     (k-1)/k by o = 0, p_a = c(P_a).
  7. Theorem 5.5 (classical zero-sum hyperplane l_1^{kr,0}): all pairwise
     distances = 2, sampled indicator bound |phi_S(x)| <= ||x||_1 / 2,
     exact evaluation (k-1)/k on every point of P_a, zero sum on l_1^{kr,0},
     and exact attainment ||c(P_a) - 0||_1 = 2*(k-1)/k.
"""

from fractions import Fraction
import itertools
import math
import sys


def check_theorem_3_2():
    """Verify Theorem 3.2 configurations for k in [2..7], r in [1..3]."""
    for k in range(2, 8):
        m = k // 2
        subsets = list(itertools.combinations(range(k), m))
        N = len(subsets)
        for r in range(1, 4):
            # Build Q_j = {q_{i,j}} in {0,1}^{r*N}
            Q = [[None] * r for _ in range(k)]
            for j in range(r):
                for i in range(k):
                    vec = [0] * (r * N)
                    for idx, A in enumerate(subsets):
                        if i in A:
                            vec[j * N + idx] = 1
                    Q[i][j] = vec

            # Check pairwise distinctness and exact intra-color diameter
            all_pts = [tuple(Q[i][j]) for i in range(k) for j in range(r)]
            assert len(set(all_pts)) == k * r, f"Collision at k={k}, r={r}"

            expected_D = 2 * math.comb(k - 2, m - 1)
            for j in range(r):
                for i1 in range(k):
                    for i2 in range(i1 + 1, k):
                        d = sum(abs(a - b) for a, b in zip(Q[i1][j], Q[i2][j]))
                        assert d == expected_D, f"Bad intra dist at k={k}, r={r}: {d} != {expected_D}"

            # Verify zero-median inequality on non-uniform rational weights & nonzero center
            lam = []
            for a in range(k):
                raw = [Fraction(a + 2 * j + 1) for j in range(r)]
                tot = sum(raw)
                lam.append([v / tot for v in raw])
            # Cyclic transversal permutations
            perms = [tuple((a + j) % k for a in range(k)) for j in range(r)]
            p = []
            for a in range(k):
                pa = [Fraction(0)] * (r * N)
                for j in range(r):
                    qi = Q[perms[j][a]][j]
                    for c in range(r * N):
                        if qi[c]:
                            pa[c] += lam[a][j]
                p.append(pa)

            # Check at o = 0 and at a nontrivial rational center o_test
            for o in ([Fraction(0)] * (r * N), [Fraction((c % 5) - 2, 7) for c in range(r * N)]):
                sum_dist = sum(abs(p[a][c] - o[c]) for a in range(k) for c in range(r * N))
                lower = k * math.comb(k - 1, m - 1)
                assert sum_dist >= lower, f"Lower bound violated at k={k}, r={r}"
                if all(v == 0 for v in o):
                    assert sum_dist == lower, f"Zero-center equality failed at k={k}, r={r}"
            ratio = Fraction(math.comb(k - 1, m - 1), expected_D)
            expected_ratio = Fraction(k - 1, 2 * (k - m))
            assert ratio == expected_ratio
    print("PASS: Theorem 3.2 (l_1 disjoint-block lower bounds for k=2..7, r=1..3)")


def check_theorem_3_4():
    """Verify Theorem 3.4 convex decomposition and leave-one-out median property."""
    for m in range(1, 6):
        k = 2 * m + 1
        # Test several probability vectors with max_i p_i <= 1/(2m)
        test_ps = [
            [Fraction(1, k)] * k,
            [Fraction(1, 2 * m)] * (2 * m) + [Fraction(0)],
            [Fraction(1, 2 * m)] + [Fraction(2 * m - 1, 2 * m * (2 * m))] * (2 * m),
        ]
        for p in test_ps:
            assert sum(p) == 1 and all(0 <= x <= Fraction(1, 2 * m) for x in p)
            w = [1 - 2 * m * x for x in p]
            assert sum(w) == 1 and all(x >= 0 for x in w)
            for i in range(k):
                recon = sum(w[l] * (Fraction(1, 2 * m) if l != i else Fraction(0)) for l in range(k))
                assert recon == p[i]

        # Test leave-one-out median optimality on sorted sequences (including ties)
        for vals in [
            [Fraction(i) for i in range(k)],
            [Fraction(0)] * (m + 1) + [Fraction(3)] * m,
            [Fraction(i * i, 7) for i in range(k)],
        ]:
            med = vals[m]
            for l in range(k):
                rem = vals[:l] + vals[l + 1 :]
                assert rem[m - 1] <= med <= rem[m], f"Median not in [b_m, b_{{m+1}}] for m={m}, l={l}"
                cost_med = sum(abs(v - med) for v in rem)
                for y in vals + [Fraction(-5), Fraction(100), (rem[m - 1] + rem[m]) / 2]:
                    cost_y = sum(abs(v - y) for v in rem)
                    assert cost_med <= cost_y
    print("PASS: Theorem 3.4 (odd-k Jung constant decomposition & leave-one-out medians, m=1..5)")


def check_theorem_3_5():
    """Verify Theorem 3.5 gap inequality and greedy spread preservation."""
    for m in range(1, 6):
        k = 2 * m + 1
        # Check gap identity & inequality on exact rational sequences
        for vals in [
            [Fraction(i) for i in range(k)],
            [Fraction(0)] * m + [Fraction(1)] * (m + 1),
            [Fraction(i**3, 11) for i in range(k)],
        ]:
            med = vals[m]
            lhs = sum(abs(v - med) for v in vals)
            pair_sum = sum(vals[j] - vals[i] for i in range(k) for j in range(i + 1, k))
            assert (m + 1) * lhs <= pair_sum
            # Check gap expansion identity
            deltas = [vals[s + 1] - vals[s] for s in range(2 * m)]
            lhs_gap = sum(min(s + 1, 2 * m - s) * deltas[s] for s in range(2 * m))
            pair_gap = sum((s + 1) * (2 * m - s) * deltas[s] for s in range(2 * m))
            assert lhs == lhs_gap and pair_sum == pair_gap

        # Check greedy spread preservation over 15 synthetic steps with spread <= 1
        S = [Fraction(0)] * k
        for step in range(1, 16):
            # distances in [0, 1] (so spread <= 1)
            d = [Fraction(((step * (i + 1) * 7) % 13), 12) for i in range(k)]
            assert max(d) - min(d) <= 1
            order_S = sorted(range(k), key=lambda a: S[a])
            d_desc = sorted(d, reverse=True)
            for idx, a in enumerate(order_S):
                S[a] += d_desc[idx]
            assert max(S) - min(S) <= 1
    print("PASS: Theorem 3.5 (odd-k median gap inequality & greedy spread preservation, m=1..5)")


def check_theorem_4_1():
    """Verify Theorem 4.1 inter-color R_c'(l_1, k, r) configurations exactly."""
    cases = [(4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3), (7, 2)]
    for k, r in cases:
        s = min(r, k // 2)
        m = (k // 2) // s
        assert s >= 2 and m >= 1 and s * m <= k // 2
        T_list = list(itertools.combinations(range(r), s))
        A_list = list(itertools.combinations(range(k), m))
        coords = [(T, As) for T in T_list for As in itertools.product(A_list, repeat=s)]
        N = len(coords)
        assert N == math.comb(r, s) * (math.comb(k, m) ** s)

        # Build q_{i,j}
        Q = [[None] * r for _ in range(k)]
        for j in range(r):
            for i in range(k):
                vec = [0] * N
                for idx, (T, As) in enumerate(coords):
                    if j in T:
                        pos = T.index(j)
                        if i in As[pos]:
                            vec[idx] = 1
                Q[i][j] = vec

        # Check pairwise distinctness
        all_pts = [tuple(Q[i][j]) for i in range(k) for j in range(r)]
        assert len(set(all_pts)) == k * r, f"Collision at R_c' k={k}, r={r}"

        # Check exact norms
        expected_norm = Fraction(N * s * m, r * k)
        assert expected_norm.denominator == 1
        for i in range(k):
            for j in range(r):
                assert sum(Q[i][j]) == expected_norm

        # Check exact intra-color distances (sample all pairs for small N)
        expected_intra = 2 * math.comb(r - 1, s - 1) * math.comb(k - 2, m - 1) * (math.comb(k, m) ** (s - 1))
        for j in range(r):
            for i1 in range(k):
                for i2 in range(i1 + 1, k):
                    d = sum(abs(a - b) for a, b in zip(Q[i1][j], Q[i2][j]))
                    assert d == expected_intra

        # Check exact inter-color distances for ALL pairs (j1 < j2, i1, i2)
        expected_inter = Fraction(N * 2 * s * m, r * k) * (1 - Fraction((s - 1) * m, (r - 1) * k))
        assert expected_inter.denominator == 1
        for j1 in range(r):
            for j2 in range(j1 + 1, r):
                for i1 in range(k):
                    for i2 in range(k):
                        d = sum(abs(a - b) for a, b in zip(Q[i1][j1], Q[i2][j2]))
                        assert d == expected_inter, f"Bad inter dist at ({k},{r}): {d} != {expected_inter}"

        # Verify at every coordinate at most floor(k/2) transversals are nonzero for the cyclic partition
        perms = [tuple((a + j) % k for a in range(k)) for j in range(r)]
        for idx, (T, As) in enumerate(coords):
            active = {a for a in range(k) if any(Q[perms[j][a]][j][idx] for j in range(r))}
            assert len(active) <= k // 2

        # Check exact lower bound ratio > 1/2
        ratio = expected_norm / expected_inter
        formula = Fraction(1, 2) / (1 - Fraction((s - 1) * m, (r - 1) * k))
        assert ratio == formula and ratio > Fraction(1, 2)
    print(f"PASS: Theorem 4.1 (exact R_c'(l_1, k, r) configurations for {len(cases)} pairs)")


def check_theorem_5_2():
    """Check the H_{sk} blocks in Lemma 5.1 used in Theorem 5.2."""
    for k in range(2, 7):
        for s in range(1, 4):
            n = s * k
            blocks = [set(range(i * s, (i + 1) * s)) for i in range(k)]
            w = []
            for i in range(k):
                vec = [Fraction(-(k - 1), k) if t in blocks[i] else Fraction(1, k) for t in range(n)]
                assert sum(vec) == 0, "Not in H_{sk}"
                w.append(vec)
            for i1 in range(k):
                for i2 in range(i1 + 1, k):
                    d = max(abs(a - b) for a, b in zip(w[i1], w[i2]))
                    assert d == 1
            # Test dual inequality with nontrivial weights and y in H_{sk}
            lam = [Fraction(a + 1, k * (k + 1) // 2) for a in range(k)]
            y_raw = [Fraction((t * 3 + 1) % 7) for t in range(n)]
            mean = sum(y_raw) / n
            y = [v - mean for v in y_raw]
            assert sum(y) == 0
            lhs = sum(max(abs(lam[a] * w[a][t] - y[t]) for t in range(n)) for a in range(k))
            rhs = Fraction(k - 1, k) * sum(lam)
            assert lhs >= rhs
    print("PASS: Lemma 5.1 & Theorem 5.2 (H_{sk} zero-sum, diameter=1, and dual bound)")


def check_theorem_5_3():
    """Verify Theorem 5.3 (V_{k,r} generators, diameter=1, dual functionals, primal attainment)."""
    for k in range(2, 6):
        for r in range(2, 5):
            n = k * r
            # Generators e_{i,j} - e_{i',j'} for 0 <= j < j' < r
            gens = []
            for j1 in range(r):
                for j2 in range(j1 + 1, r):
                    for i1 in range(k):
                        for i2 in range(k):
                            g = [Fraction(0)] * n
                            g[i1 * r + j1] = Fraction(1)
                            g[i2 * r + j2] = Fraction(-1)
                            gens.append(g)

            # Build q_{i,j} = e_{i,j} - (1/n) 1
            Q = [[None] * r for _ in range(k)]
            for i in range(k):
                for j in range(r):
                    v = [Fraction(-1, n)] * n
                    v[i * r + j] += 1
                    assert sum(v) == 0
                    Q[i][j] = v

            # Check distinctness
            all_pts = [tuple(Q[i][j]) for i in range(k) for j in range(r)]
            assert len(set(all_pts)) == n

            # Check q_{i,j} - q_{i',j'} is a +- generator for j != j'
            gen_set = {tuple(g) for g in gens} | {tuple(-x for x in g) for g in gens}
            for j1 in range(r):
                for j2 in range(j1 + 1, r):
                    for i1 in range(k):
                        for i2 in range(k):
                            diff = tuple(a - b for a, b in zip(Q[i1][j1], Q[i2][j2]))
                            assert diff in gen_set

            # Check witness psi(x) = sum_i x_{i,0} proves exact diam' = 1
            psi = [Fraction(1) if (coord % r) == 0 else Fraction(0) for coord in range(n)]
            psi_dual = max(abs(sum(p * x for p, x in zip(psi, g))) for g in gens)
            assert psi_dual == 1
            assert sum(p * (a - b) for p, a, b in zip(psi, Q[0][0], Q[0][1])) == 1

            # Check dual functionals phi_a for the cyclic transversal partition
            perms = [tuple((a + j) % k for a in range(k)) for j in range(r)]
            phis = []
            for a in range(k):
                phi = [Fraction(0)] * n
                for j in range(r):
                    phi[perms[j][a] * r + j] = Fraction(1)
                # Dual norm on V_{k,r}
                dual_norm = max(abs(sum(p * x for p, x in zip(phi, g))) for g in gens)
                assert dual_norm == 1
                # Evaluation on every point of P_a equals (k-1)/k
                for j in range(r):
                    val = sum(p * x for p, x in zip(phi, Q[perms[j][a]][j]))
                    assert val == Fraction(k - 1, k)
                phis.append(phi)

            # Check sum_a phi_a = 1 (hence vanishes identically on V_{k,r})
            sum_phi = [sum(phis[a][coord] for a in range(k)) for coord in range(n)]
            assert all(v == 1 for v in sum_phi)

            # Explicit primal attainment of (k-1)/k: for P_a = {q_{a,j}}, c(P_a) - 0
            # decomposes as (1/(k*r)) sum_{b != a} sum_{j=0}^{r-1} (e_{a,j} - e_{b,(j+1)%r})
            # which has sum of absolute weights = (k-1)*r / (k*r) = (k-1)/k!
            for a in range(k):
                c_a = [sum(Q[a][j][coord] for j in range(r)) / r for coord in range(n)]
                recon = [Fraction(0)] * n
                total_wt = Fraction(0)
                w_term = Fraction(1, k * r)
                for b in range(k):
                    if b == a:
                        continue
                    for j in range(r):
                        j2 = (j + 1) % r
                        # generator e_{a,j} - e_{b,j2}
                        recon[a * r + j] += w_term
                        recon[b * r + j2] -= w_term
                        total_wt += w_term
                assert recon == c_a, f"Primal decomposition failed for V_{{{k},{r}}}"
                assert total_wt == Fraction(k - 1, k)
    print("PASS: Theorem 5.3 (V_{k,r} dual functionals, exact diam'=1, and primal (k-1)/k certificate)")


def check_theorem_5_5():
    """Verify Theorem 5.5 (classical zero-sum hyperplane l_1^{kr,0} maximizer)."""
    for k in range(2, 7):
        for r in range(1, 5):
            n = k * r
            Q = [[None] * r for _ in range(k)]
            for i in range(k):
                for j in range(r):
                    v = [Fraction(-1, n)] * n
                    v[i * r + j] += 1
                    assert sum(v) == 0
                    Q[i][j] = v

            # Check all pairwise l_1 distances equal 2
            pts = [Q[i][j] for i in range(k) for j in range(r)]
            for a in range(n):
                for b in range(a + 1, n):
                    d = sum(abs(x - y) for x, y in zip(pts[a], pts[b]))
                    assert d == 2

            # Cyclic transversal partition + non-uniform convex weights + nontrivial zero-sum center o
            perms = [tuple((a + j) % k for a in range(k)) for j in range(r)]
            lam = []
            for a in range(k):
                raw = [Fraction(a + 2 * j + 1) for j in range(r)]
                tot = sum(raw)
                lam.append([v / tot for v in raw])
            p = []
            for a in range(k):
                pa = [Fraction(0)] * n
                for j in range(r):
                    q = Q[perms[j][a]][j]
                    for c in range(n):
                        pa[c] += lam[a][j] * q[c]
                assert sum(pa) == 0
                p.append(pa)

            o_raw = [Fraction((c * 5 + 1) % 7) for c in range(n)]
            mean = sum(o_raw) / n
            o = [v - mean for v in o_raw]
            assert sum(o) == 0

            # Indicator functionals S_a = {(perms[j][a], j) : j in range(r)}
            sum_phi_o = Fraction(0)
            sum_norm = Fraction(0)
            for a in range(k):
                S_a = {perms[j][a] * r + j for j in range(r)}
                phi_pa = sum(p[a][c] for c in S_a)
                assert phi_pa == Fraction(k - 1, k)
                diff = [p[a][c] - o[c] for c in range(n)]
                phi_diff = sum(diff[c] for c in S_a)
                l1_diff = sum(abs(v) for v in diff)
                assert abs(phi_diff) <= l1_diff / 2
                sum_phi_o += sum(o[c] for c in S_a)
                sum_norm += l1_diff
            assert sum_phi_o == 0
            assert sum_norm >= 2 * (k - 1)

            # Check exact primal attainment by centroids c(P_a) and o = 0:
            # c(P_a) has r entries equal to 1/r - 1/(kr) = (k-1)/(kr) and (k-1)r entries equal to -1/(kr),
            # so ||c(P_a)||_1 = r*(k-1)/(kr) + (k-1)*r/(kr) = 2*(k-1)/k!
            for a in range(k):
                c_a = [sum(Q[perms[j][a]][j][c] for j in range(r)) / r for c in range(n)]
                assert sum(abs(v) for v in c_a) == Fraction(2 * (k - 1), k)
    print("PASS: Theorem 5.5 (l_1^{kr,0} pairwise dist=2, dual bound, and exact primal 2(k-1)/k)")


def main():
    check_theorem_3_2()
    check_theorem_3_4()
    check_theorem_3_5()
    check_theorem_4_1()
    check_theorem_5_2()
    check_theorem_5_3()
    check_theorem_5_5()
    print("ALL EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
