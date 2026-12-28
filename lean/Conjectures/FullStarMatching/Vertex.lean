import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Basic solutions of linear programs

A nonnegative solution of a system of linear equations can be replaced by one with independent
columns, inside the old support, without decreasing a linear objective. For integral columns of
squared length at most `S` a basic solution has a common denominator that divides the right-hand
denominator times an integer in `[1, S ^ k]`, where `k` is the size of its support. The bound
replaces Hadamard's inequality: the Gram matrix is positive semidefinite with trace at most `k S`,
so its determinant is at most `S ^ k` by comparing the arithmetic and geometric means of its
eigenvalues.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {R K : Type*} [Fintype R] [Fintype K]

/-- The columns of `N` in the support of `u` are linearly independent. -/
def Indep (N : K → R → ℝ) (u : K → ℝ) : Prop :=
  ∀ y : K → ℝ, (∀ k, u k = 0 → y k = 0) → (∀ r, ∑ k, y k * N k r = 0) → y = 0

theorem exists_vertex (N : K → R → ℝ)
    (hpos : ∀ y : K → ℝ, (∀ k, 0 ≤ y k) → (∀ r, ∑ k, y k * N k r = 0) → y = 0)
    (ψ : K → ℝ) (x : K → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∃ u : K → ℝ, (∀ k, 0 ≤ u k) ∧ (∀ r, ∑ k, u k * N k r = ∑ k, x k * N k r) ∧
      (∀ k, x k = 0 → u k = 0) ∧ ∑ k, x k * ψ k ≤ ∑ k, u k * ψ k ∧ Indep N u := by
  induction hn : (univ.filter fun k => x k ≠ 0).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hI : Indep N x
  · exact ⟨x, hx, fun _ => rfl, fun _ h => h, le_rfl, hI⟩
  unfold Indep at hI
  push Not at hI
  obtain ⟨y0, hy0s, hy0N, hy0⟩ := hI
  obtain ⟨y, hys, hyN, hy, hyψ⟩ : ∃ y : K → ℝ, (∀ k, x k = 0 → y k = 0) ∧
      (∀ r, ∑ k, y k * N k r = 0) ∧ y ≠ 0 ∧ 0 ≤ ∑ k, y k * ψ k := by
    by_cases h : 0 ≤ ∑ k, y0 k * ψ k
    · exact ⟨y0, hy0s, hy0N, hy0, h⟩
    · refine ⟨-y0, fun k hk => by simp [hy0s k hk], fun r => ?_, by simpa using hy0, ?_⟩
      · simp [neg_mul, sum_neg_distrib, hy0N r]
      · simp only [Pi.neg_apply, neg_mul, sum_neg_distrib]; linarith
  have hneg : (univ.filter fun k => y k < 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hy (hpos y (fun k => not_lt.1 (h (mem_univ k))) hyN)
  obtain ⟨k0, hk0, hmin⟩ := exists_min_image _ (fun k => x k / (-y k)) hneg
  have hyk0 : y k0 < 0 := (mem_filter.1 hk0).2
  set t := x k0 / (-y k0) with ht
  have ht0 : 0 ≤ t := div_nonneg (hx _) (by linarith)
  let x' : K → ℝ := fun k => x k + t * y k
  have hx' : ∀ k, 0 ≤ x' k := by
    intro k
    by_cases hk : y k < 0
    · have h1 := hmin k (mem_filter.2 ⟨mem_univ _, hk⟩)
      have h2 : t * (-y k) ≤ x k := by
        rw [← le_div_iff₀ (by linarith)]; exact h1
      simp only [x']; linarith
    · have := mul_nonneg ht0 (not_lt.1 hk)
      have := hx k
      simp only [x']; linarith
  have hx'0 : ∀ k, x k = 0 → x' k = 0 := fun k hk => by simp [x', hk, hys k hk]
  have hx'k0 : x' k0 = 0 := by
    have := hyk0.ne
    simp only [x', ht]; field_simp; ring
  have hxk0 : x k0 ≠ 0 := fun h => by rw [hys k0 h] at hyk0; exact lt_irrefl _ hyk0
  have hcard : (univ.filter fun k => x' k ≠ 0).card < n := by
    rw [← hn]
    refine card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
    · rw [mem_filter] at hk ⊢
      exact ⟨mem_univ _, fun h => hk.2 (hx'0 k h)⟩
    · exact (mem_filter.1 (h (mem_filter.2 ⟨mem_univ k0, hxk0⟩))).2 hx'k0
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := ih _ hcard x' hx' rfl
  refine ⟨u, h1, fun r => ?_, fun k hk => h3 k (hx'0 k hk), le_trans ?_ h4, h5⟩
  · rw [h2]
    simp only [x', add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hyN, mul_zero, add_zero]
  · simp only [x', add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    have := mul_nonneg ht0 hyψ
    linarith

theorem card_support_le {R' : Type*} [Fintype R'] {N : K → R → ℝ} {u : K → ℝ} (hI : Indep N u)
    (N' : K → R' → ℝ)
    (h : ∀ y : K → ℝ, (∀ r, ∑ k, y k * N' k r = 0) → ∀ r, ∑ k, y k * N k r = 0) :
    (univ.filter fun k => u k ≠ 0).card ≤ Fintype.card R' := by
  have hli : LinearIndependent ℝ fun k : {k // u k ≠ 0} => N' k := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    let y : K → ℝ := fun k => if h : u k ≠ 0 then g ⟨k, h⟩ else 0
    have hy : ∀ f : K → ℝ, ∑ k, y k * f k = ∑ k : {k // u k ≠ 0}, g k * f k := by
      intro f
      rw [← sum_filter_add_sum_filter_not univ (fun k => u k ≠ 0),
        sum_eq_zero (s := univ.filter fun k => ¬ u k ≠ 0), add_zero]
      · rw [← sum_subtype_eq_sum_filter]
        have : ((univ : Finset K).subtype fun k => u k ≠ 0) = univ := by ext; simp
        rw [this]
        refine sum_congr rfl fun k _ => ?_
        simp only [y, dite_eq_left k.2]
      · intro k hk
        simp only [y, dite_eq_right (mem_filter.1 hk).2, zero_mul]
    have := hI y (fun k hk => by simp [y, hk]) (h y fun r => by
      rw [hy]
      have := congrFun hg r
      simpa using this)
    have := congrFun this k
    simpa [y, k.2] using this
  have := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at this
  exact this

theorem prod_le_pow {ι : Type*} [Fintype ι] {S : ℝ} (hS : 0 < S) (l : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hsum : ∑ i, l i ≤ Fintype.card ι * S) : ∏ i, l i ≤ S ^ Fintype.card ι := by
  have h1 : ∏ i, l i / S ≤ 1 := by
    calc ∏ i, l i / S ≤ ∏ i, Real.exp (l i / S - 1) := by
          refine prod_le_prod₀ (fun i _ => div_nonneg (hl i) hS.le) fun i _ => ?_
          have := Real.add_one_le_exp (l i / S - 1)
          linarith
      _ = Real.exp (∑ i, (l i / S - 1)) := (Real.exp_sum _ _).symm
      _ ≤ 1 := by
          rw [Real.exp_le_one_iff, sum_sub_distrib]
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, div_eq_mul_inv, ← sum_mul]
          rw [sub_nonpos, ← div_eq_mul_inv, div_le_iff₀ hS]
          exact hsum
  rw [prod_div_distrib, prod_const, card_univ, div_le_one (pow_pos hS _)] at h1
  exact h1

/-- A basic solution of an integral system has a bounded denominator. -/
theorem denominator (n : K → R → ℤ) {S : ℕ} (hS : 1 ≤ S) (hn : ∀ k, ∑ r, n k r ^ 2 ≤ (S : ℤ))
    {u : K → ℝ} (hI : Indep (fun k r => (n k r : ℝ)) u) {q : ℕ} (hq : 1 ≤ q)
    (hu : ∀ r, ∑ k, u k * (n k r : ℝ) = 1 / q) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ S ^ (univ.filter fun k => u k ≠ 0).card ∧
      ∀ k, ∃ z : ℤ, (q * g : ℝ) * u k = z := by
  let κ := {k // u k ≠ 0}
  let N : Matrix R κ ℤ := fun r k => n k r
  let G : Matrix κ κ ℤ := N.transpose * N
  let NR : Matrix R κ ℝ := fun r k => (n k r : ℝ)
  let GR : Matrix κ κ ℝ := NR.conjTranspose * NR
  have hGRe : ∀ i j, GR i j = ∑ r, (n i r : ℝ) * n j r := by
    intro i j
    simp only [GR, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    rfl
  have hGe : ∀ i j, G i j = ∑ r, n i r * n j r := by
    intro i j
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
    rfl
  have hGR : GR = G.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [Matrix.map_apply, hGRe, hGe]; push_cast; rfl
  have hpsd : GR.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self NR
  have hdetR : GR.det = (G.det : ℝ) := by
    rw [hGR]; exact (Int.cast_det G).symm
  have hdet_le : GR.det ≤ (S : ℝ) ^ Fintype.card κ := by
    have h1 := hpsd.isHermitian.det_eq_prod_eigenvalues
    have h2 := hpsd.isHermitian.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at h1 h2
    rw [h1]
    refine prod_le_pow (by exact_mod_cast hS) _ hpsd.eigenvalues_nonneg ?_
    rw [← h2, Matrix.trace]
    calc ∑ i, GR.diag i ≤ ∑ _i : κ, (S : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have h3 : GR.diag i = ((∑ r, n i r ^ 2 : ℤ) : ℝ) := by
            rw [Matrix.diag_apply, hGRe]; push_cast; simp only [pow_two]
          rw [h3]; exact_mod_cast hn i
      _ = _ := by simp
  have hdet_ne : GR.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : NR.mulVec v = 0 := by
      have := Matrix.conjTranspose_mul_self_mulVec_eq_zero NR v
      exact this.1 hv0
    let y : K → ℝ := fun k => if h : u k ≠ 0 then v ⟨k, h⟩ else 0
    have hy := hI y (fun k hk => by simp [y, hk]) (fun r => by
      have h2 := congrFun h1 r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h2
      rw [← h2, ← sum_filter_add_sum_filter_not univ (fun k => u k ≠ 0),
        sum_eq_zero (s := univ.filter fun k => ¬ u k ≠ 0), add_zero]
      · rw [← sum_subtype_eq_sum_filter]
        have : ((univ : Finset K).subtype fun k => u k ≠ 0) = univ := by ext; simp
        rw [this]
        refine sum_congr rfl fun k _ => ?_
        simp only [y, dite_eq_left k.2, NR]; ring
      · intro k hk
        simp only [y, dite_eq_right (mem_filter.1 hk).2, zero_mul])
    refine hv (funext fun k => ?_)
    have := congrFun hy k
    simpa [y, k.2] using this
  have hdet_pos : 0 < GR.det := lt_of_le_of_ne hpsd.det_nonneg hdet_ne.symm
  have hGpos : 0 < G.det := by rw [hdetR] at hdet_pos; exact_mod_cast hdet_pos
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le hGpos.le
  have hgR : (g : ℝ) = GR.det := by rw [hdetR, hg]; simp
  refine ⟨g, by omega, ?_, fun k => ?_⟩
  · rw [← Fintype.card_subtype]
    have : (g : ℝ) ≤ (S : ℝ) ^ Fintype.card κ := by rw [hgR]; exact hdet_le
    exact_mod_cast this
  · by_cases hk : u k = 0
    · exact ⟨0, by simp [hk]⟩
    let w : κ → ℝ := fun k => u k
    have h1 : NR.mulVec w = fun _ => 1 / (q : ℝ) := by
      funext r
      rw [← hu r]
      simp only [Matrix.mulVec, dotProduct]
      rw [← sum_filter_add_sum_filter_not univ (fun k => u k ≠ 0) (fun k => u k * (n k r : ℝ)),
        sum_eq_zero (s := univ.filter fun k => ¬ u k ≠ 0), add_zero]
      · rw [← sum_subtype_eq_sum_filter]
        have : ((univ : Finset K).subtype fun k => u k ≠ 0) = univ := by ext; simp
        rw [this]
        exact sum_congr rfl fun k _ => by simp only [NR, w]; ring
      · intro k hk
        have := (mem_filter.1 hk).2
        rw [not_not] at this
        rw [this, zero_mul]
    have h2 : GR.mulVec w = fun i : κ => ((∑ r, n i r : ℤ) : ℝ) / q := by
      rw [← Matrix.mulVec_mulVec, h1]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_trivial]
      rw [← sum_mul]; push_cast; rw [mul_one_div]
    have h3 : GR.det • w = GR.adjugate.mulVec (GR.mulVec w) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h4 : GR.adjugate = G.adjugate.map (Int.cast : ℤ → ℝ) := by
      rw [hGR]; exact (RingHom.map_adjugate (Int.castRingHom ℝ) G).symm
    refine ⟨∑ i, G.adjugate ⟨k, hk⟩ i * ∑ r, n i r, ?_⟩
    have h5 := congrFun h3 ⟨k, hk⟩
    rw [h2, h4] at h5
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, w] at h5
    rw [hgR, mul_assoc, h5, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    field_simp

end FullStarMatching
