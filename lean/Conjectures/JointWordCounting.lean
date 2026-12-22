import Conjectures.JointWordEdges

/-! Count all arrays of each empirical type, then all histograms. The
polynomial overhead is per independent generator, including unused ones. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

/-- There are at most (N+1)^m histograms. The factor g is the number of
independent generators, regardless of how many times they are used. -/
def bound (N m B g : ℕ) (δ : ℝ) : ℝ :=
  ((N : ℝ) + 1) ^ m * Real.exp (g * testCost N m B - N * δ)

namespace Circuits

variable {I A V C : Type*} [Fintype I] [Fintype A] [Fintype V] [Fintype C]
  (c : Circuits I A) (r : A → I → Equiv.Perm C) (target : A → Bool) (B : ℕ) (δ : ℝ)

/-- A tuple is exceptional if even one possible row array has excess at
least δ while satisfying the signed incidence constraints. -/
def LargeExcess (g : {a // target a = true} → Equiv.Perm V) : Prop :=
  ∃ x : V → I → C, δ ≤ c.excess target (empirical x) ∧ c.Admits r target x B g

variable [Nonempty V]

theorem one_histogram (x : V → I → C) (hd : δ ≤ c.excess target (empirical x)) :
    fraction (fun g => ∃ y : V → I → C,
      empirical y = empirical x ∧ c.Admits r target y B g) ≤
    Real.exp (Fintype.card {a // target a = true} *
      testCost (Fintype.card V) (Fintype.card (I → C)) B - Fintype.card V * δ) := by
  let T := {y : V → I → C // empirical y = empirical x}
  let K := (Fintype.card {a // target a = true} : ℝ) *
    testCost (Fintype.card V) (Fintype.card (I → C)) B
  let N : ℝ := Fintype.card V
  let H := projectedEntropy (empirical x) univ
  have ratio (y : T) :
      fraction (c.Admits r target y.val B) ≤ Real.exp (K - N * (δ + H)) := by
    refine (c.admits_ratio r target y.val B).trans (Real.exp_le_exp.mpr ?_)
    rw [y.property]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (Nat.cast_nonneg _)) _
  refine (fraction_cover (fun y : T => c.Admits r target y.val B) ?_ ratio).trans ?_
  · rintro g ⟨y,hy,ha⟩
    exact ⟨⟨y,hy⟩,ha⟩
  · refine (mul_le_mul_of_nonneg_right (type_class_card x) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    change Real.exp (N * H + (K - N * (δ + H))) = Real.exp (K - N * δ)
    congr 1
    ring

theorem excess_bound :
    fraction (c.LargeExcess (V := V) r target B δ) ≤
      bound (Fintype.card V) (Fintype.card (I → C)) B (Fintype.card {a // target a = true}) δ := by
  let T := (I → C) → Fin (Fintype.card V + 1)
  let R := fun (t : T) (g : {a // target a = true} → Equiv.Perm V) =>
    ∃ x : V → I → C, histogram x = t ∧ δ ≤ c.excess target (empirical x) ∧ c.Admits r target x B g
  have cover (g) (h : c.LargeExcess (V := V) r target B δ g) : ∃ t, R t g := by
    obtain ⟨x,hd,ha⟩ := h
    exact ⟨histogram x,x,rfl,hd,ha⟩
  have per_type (t : T) : fraction (R t) ≤
      Real.exp (Fintype.card {a // target a = true} *
        testCost (Fintype.card V) (Fintype.card (I → C)) B - Fintype.card V * δ) := by
    by_cases h : ∃ g, R t g
    · obtain ⟨_,x,hx,hd,_⟩ := h
      refine le_trans (fraction_mono ?_) (c.one_histogram r target B δ x hd)
      rintro g ⟨y,hy,_,ha⟩
      exact ⟨y,empirical_of_histogram (hy.trans hx.symm),ha⟩
    rw [fraction_zero (not_exists.mp h)]
    exact (Real.exp_pos _).le
  simpa only [bound,T,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    using fraction_cover R cover per_type

end Circuits

/-- Compare with a positive power of the original two-generator bound,
spreading the exponential saving over all of its factors. -/
theorem bound_le (N m B g : ℕ) (δ : ℝ) :
    bound N m B g δ ≤ (typeBound N m B (δ / (g + 1 : ℝ))) ^ (g+1) := by
  have hc : 0 ≤ testCost N m B := by
    unfold testCost
    have ha : 0 ≤ Real.log ((N : ℝ) * m + 1) := Real.log_nonneg (by simp; positivity)
    have hb : 0 ≤ Real.log (N + 1 : ℝ) := Real.log_nonneg (by simp)
    positivity
  unfold bound typeBound
  rw [mul_pow,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
  have he : (g + 1 : ℝ) * (2 * testCost N m B - N * (δ / (g + 1 : ℝ))) =
      (g + 1 : ℝ) * 2 * testCost N m B - N * δ := by
    field_simp
  rw [he]
  have hh : 1 ≤ ((N : ℝ) + 1) ^ m := one_le_pow₀ (by simp)
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh)
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ (g + 1) * 2 by linarith [Nat.cast_nonneg (α := ℝ) g]) hc) le_rfl

theorem bound_vanishes (m B g : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun N => bound N m B g δ) atTop (𝓝 0) := by
  have ht := (typeBound_tendsto_zero m B (div_pos hd
    (show (0 : ℝ) < g + 1 by positivity))).pow (g+1)
  rw [zero_pow (by omega : g+1 ≠ 0)] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun N => by unfold bound; positivity) (fun N => bound_le N m B g δ)

end
end FerayNonpower.Joint
