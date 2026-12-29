import Conjectures.BukhGraphMultiplicity.Spectral
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The trace obstruction

A gap of order `√n` between `E_s(n, μ)` and `n / d` when the conjugates of `μ` have positive sum.
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

/-- The sum of the conjugates of a totally real number. -/
noncomputable def conjTrace (μ : ℝ) : ℝ := ((minpoly ℚ μ).aroots ℝ).sum

/-- All conjugates of a totally real algebraic integer, with the facts used about them. -/
structure Conj (μ : ℝ) (e : ℕ) (r : Fin (e + 1) → ℝ) : Prop where
  deg_eq : deg μ = e + 1
  mono : StrictMono r
  roots : RealRoots (minpoly ℤ μ) e r
  iff : ∀ z : ℝ, aeval z (minpoly ℚ μ) = 0 ↔ ∃ j, r j = z
  mem : ∃ j, r j = μ
  integral : IsIntegral ℚ μ

theorem TotallyRealInt.exists_conj {μ : ℝ} (h : TotallyRealInt μ) :
    ∃ (e : ℕ) (r : Fin (e + 1) → ℝ), Conj μ e r := by
  obtain ⟨e, r, h1, h2, h3, h4, h5⟩ := h.exists_realRoots
  refine ⟨e, r, h1, h2, h3, fun z => ?_, h5, h.1.tower_top⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h.1, aeval_map_algebraMap]
  exact h4 z

variable {μ : ℝ} {e : ℕ} {r : Fin (e + 1) → ℝ}

theorem Conj.conjTrace_eq (h : Conj μ e r) : conjTrace μ = ∑ j, r j := by
  have hsep : (minpoly ℚ μ).Separable := (minpoly.irreducible h.integral).separable
  have h1 : (minpoly ℚ μ).aroots ℝ = univ.val.map r := by
    refine (Multiset.Nodup.ext (nodup_roots hsep.map)
      ((Multiset.nodup_map_iff_of_injective h.mono.injective).2 univ.nodup)).2 fun z => ?_
    rw [mem_aroots, h.iff, Multiset.mem_map]
    simp only [Finset.mem_val, mem_univ, true_and, ne_eq, minpoly.ne_zero h.integral,
      not_false_eq_true]
  rw [conjTrace, h1]; rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Summing a function of the eigenvalues over the conjugate eigenvalues. -/
theorem Conj.sum_conj (h : Conj μ e r) {H : Matrix n n ℤ} (hH : H.IsSymm) {ev : n → ℝ}
    (hev : ∀ z, #{i | ev i = z} = mult (H.map (Int.cast : ℤ → ℝ)) z)
    [DecidablePred fun k => ∃ j, r j = ev k] (g : ℝ → ℝ) :
    ∑ k, (if ∃ j, r j = ev k then g (ev k) else 0) =
      mult (H.map (Int.cast : ℤ → ℝ)) μ * ∑ j, g (r j) := by
  have h1 : ∀ k, (if ∃ j, r j = ev k then g (ev k) else 0) =
      ∑ j, if ev k = r j then g (r j) else 0 := fun k => by
    split_ifs with hk
    · obtain ⟨j, hj⟩ := hk
      rw [Finset.sum_eq_single_of_mem j (mem_univ j), ite_eq_left hj.symm, hj]
      intro i _ hij
      exact ite_eq_right fun h' => hij (h.mono.injective (by rw [← h', hj]))
    · push Not at hk
      exact (Finset.sum_eq_zero fun j _ => ite_eq_right (hk j).symm).symm
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, hev, mult_conj hH h.integral ((h.iff _).2 ⟨j, rfl⟩),
    nsmul_eq_mul]

/-- The number of exceptional eigenvalues. -/
theorem Conj.card_exceptional (h : Conj μ e r) {H : Matrix n n ℤ} (hH : H.IsSymm) {ev : n → ℝ}
    (hev : ∀ z, #{i | ev i = z} = mult (H.map (Int.cast : ℤ → ℝ)) z)
    [DecidablePred fun k => ∃ j, r j = ev k] :
    #{k | ¬ ∃ j, r j = ev k} + deg μ * mult (H.map (Int.cast : ℤ → ℝ)) μ = Fintype.card n := by
  have h1 := h.sum_conj hH hev fun _ => 1
  rw [Finset.sum_boole] at h1
  have h2 : #{k | ∃ j, r j = ev k} = deg μ * mult (H.map (Int.cast : ℤ → ℝ)) μ := by
    rw [h.deg_eq, mul_comm]
    have : ((#{k | ∃ j, r j = ev k} : ℕ) : ℝ) =
        (mult (H.map (Int.cast : ℤ → ℝ)) μ * (e + 1) : ℕ) := by
      rw [h1]; simp
    exact_mod_cast this
  rw [← h2, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

omit [DecidableEq n] in
/-- The entrywise square minus the matrix has small rank. -/
theorem rank_hadamard_le {S : Type*} [Fintype S] (P Q : Matrix n S ℝ) :
    (Matrix.of fun i j => (P * Qᵀ) i j ^ 2 - (P * Qᵀ) i j).rank ≤
      Fintype.card S ^ 2 + Fintype.card S := by
  have h : (Matrix.of fun i j => (P * Qᵀ) i j ^ 2 - (P * Qᵀ) i j) =
      fromCols (Matrix.of fun i (s : S × S) => P i s.1 * P i s.2) P *
        fromRows (Matrix.of fun (s : S × S) j => Q j s.1 * Q j s.2) (-Qᵀ) := by
    rw [fromCols_mul_fromRows, Matrix.mul_neg, ← sub_eq_add_neg]
    ext i j
    simp only [of_apply, Matrix.sub_apply, Matrix.mul_apply, transpose_apply, pow_two,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  simp [pow_two]

/-- The basic inequality: with `m` the multiplicity and `s = n - d m`, the trace `m T` is at most
of order `s √n`. -/
theorem Conj.trace_ineq (h : Conj μ e r) (hT : 0 < conjTrace μ) {N : ℕ}
    (G : SimpleGraph (Fin N)) :
    ((graphMult G μ : ℝ) * conjTrace μ) ^ 2 ≤
      (((N - deg μ * graphMult G μ : ℕ) : ℝ) ^ 2 + (N - deg μ * graphMult G μ : ℕ)) *
        (((1 + ∑ j, |r j|) * ∑ j, |r j|) ^ 2 * N) := by
  classical
  set A := (G.adjMatrix ℤ).map (Int.cast : ℤ → ℝ) with hA
  have hAs : A.IsSymm := isSymm_cast (G.isSymm_adjMatrix)
  obtain ⟨U, ev, hU, hU', hAU, hev, -⟩ := exists_spectral hAs
  rw [graphMult_eq_int, ← hA]
  set m := mult A μ
  set L := ∑ j, |r j|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrL : ∀ j, |r j| ≤ L := fun j =>
    Finset.single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hs := h.card_exceptional (G.isSymm_adjMatrix (α := ℤ)) hev
  have hsum := h.sum_conj (G.isSymm_adjMatrix (α := ℤ)) hev fun x => x
  rw [Fintype.card_fin, ← hA] at hs
  set φ : Fin N → ℝ := fun k => if ∃ j, r j = ev k then ev k else 0 with hφ
  have hφL : ∀ k, |φ k| ≤ L := fun k => by
    simp only [hφ]
    split_ifs with hk
    · obtain ⟨j, hj⟩ := hk; rw [← hj]; exact hrL j
    · simpa using hL
  set M := fcal U φ with hM
  have hMs : M.IsSymm := fcal_isSymm φ
  let S := {k : Fin N // ¬ ∃ j, r j = ev k}
  let P : Matrix (Fin N) S ℝ := Matrix.of fun i k => ev k.1 * U i k.1
  let Q : Matrix (Fin N) S ℝ := Matrix.of fun i k => U i k.1
  have hR : P * Qᵀ = A - M := by
    ext i j
    rw [Matrix.sub_apply, hAU, hM, fcal_apply, fcal_apply, ← Finset.sum_sub_distrib,
      Matrix.mul_apply]
    have h1 : ∀ k, ev k * (U i k * U j k) - φ k * (U i k * U j k) =
        if ¬ ∃ j, r j = ev k then ev k * (U i k * U j k) else 0 := fun k => by
      simp only [hφ]; split_ifs <;> simp
    simp only [h1]
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun k => ¬ ∃ j, r j = ev k) (by simp)]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [P, Q, of_apply, transpose_apply, mul_assoc]
  set B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (P * Qᵀ) i j ^ 2 - (P * Qᵀ) i j with hB
  have hBs : B.IsSymm := by
    ext i j
    simp only [hB, hR, transpose_apply, of_apply, Matrix.sub_apply]
    rw [hAs.apply, hMs.apply]
  have hA01 : ∀ i j, A i j ^ 2 = A i j := fun i j => by
    simp only [hA, map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  have hA0 : ∀ i, A i i = 0 := fun i => by simp [hA]
  have hA1 : ∀ i j, |1 - 2 * A i j| = 1 := fun i j => by
    simp only [hA, map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hrank : (B.rank : ℝ) ≤ ((N - deg μ * m : ℕ) : ℝ) ^ 2 + (N - deg μ * m : ℕ) := by
    have h1 := rank_hadamard_le P Q
    have h2 : Fintype.card S = N - deg μ * m := by
      rw [Fintype.card_subtype]; exact (Nat.sub_eq_of_eq_add hs.symm).symm
    rw [h2] at h1
    exact_mod_cast h1
  have htr : (m : ℝ) * conjTrace μ ≤ B.trace := by
    rw [h.conjTrace_eq, ← hsum]
    change ∑ k, φ k ≤ _
    rw [← trace_fcal hU, Matrix.trace, Matrix.trace]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [diag_apply, hB, hR, of_apply, Matrix.sub_apply, hA0]
    nlinarith [sq_nonneg (M i i)]
  have hBF : ∑ i, ∑ j, B i j ^ 2 ≤ ((1 + L) * L) ^ 2 * N := by
    have h1 : ∀ i j, B i j ^ 2 ≤ (1 + L) ^ 2 * M i j ^ 2 := fun i j => by
      have h2 : B i j = (1 - 2 * A i j + M i j) * M i j := by
        simp only [hB, hR, of_apply, Matrix.sub_apply]
        linear_combination hA01 i j
      rw [h2, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 : |1 - 2 * A i j + M i j| ≤ 1 + L :=
        (abs_add_le _ _).trans (add_le_add (hA1 i j).le (abs_fcal_le hU' hφL i j))
      exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
    calc ∑ i, ∑ j, B i j ^ 2 ≤ ∑ i, ∑ j, (1 + L) ^ 2 * M i j ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = (1 + L) ^ 2 * ∑ k, φ k ^ 2 := by
          rw [← sum_sq_fcal hU]; simp only [Finset.mul_sum]
          rfl
      _ ≤ (1 + L) ^ 2 * ∑ _k : Fin N, L ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
          exact sq_le_sq' (abs_le.1 (hφL k)).1 (abs_le.1 (hφL k)).2
      _ = _ := by simp; ring
  have hmT : 0 ≤ (m : ℝ) * conjTrace μ := by positivity
  calc ((m : ℝ) * conjTrace μ) ^ 2 ≤ B.trace ^ 2 := pow_le_pow_left₀ hmT htr 2
    _ ≤ B.rank * ∑ i, ∑ j, B i j ^ 2 := trace_sq_le hBs
    _ ≤ _ := mul_le_mul hrank hBF
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end BukhGraphMultiplicity
