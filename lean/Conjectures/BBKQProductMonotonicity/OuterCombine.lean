import Conjectures.BBKQProductMonotonicity.OuterCell
import Conjectures.BBKQProductMonotonicity.OuterSmall

/-!
# The outer arc for all factors

`gain A B s θ` is the exponent by which the product at `s + i θ` is smaller than at `s`. This module
turns the bounds for the factors `z i` into bounds for `gain`.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- The damping exponent of `∏ sinh ((z i + B) u) / sinh (z i u)` at `u = s + i θ`. -/
noncomputable def gain (A B : ℕ) (s θ : ℝ) : ℝ :=
  ∑ i ∈ range A, (ell s θ (zz i) - ell s θ (zz i + B))

theorem gain_eq (A B : ℕ) (s θ : ℝ) :
    gain A B s θ = ∑ i ∈ range A, ell s θ (zz i) - ∑ i ∈ range A, ell s θ (zz i + B) :=
  sum_sub_distrib ..

theorem meanExp_le_one {x : ℝ} (hx : 0 < x) : meanExp x ≤ 1 := by
  rw [meanExp, div_le_one (by positivity)]
  linarith [add_one_le_exp (-(2 * x))]

theorem meanExp_le {x p m : ℝ} (hp : 0 < p) (hx : p ≤ x) (h : 1 - 2 * p * m ≤ exp (-(2 * p))) :
    meanExp x ≤ m := by
  refine (meanExp_anti hp hx).trans ?_
  rw [meanExp, div_le_iff₀ (by positivity)]
  linarith

theorem exp_neg_le_of_sum {y E Q : ℝ} (hE : 0 < E) (hQ : E * Q = 1) (hy : 0 ≤ y)
    (h : Q ≤ ∑ k ∈ range 14, y ^ k / k.factorial) : exp (-y) ≤ E := by
  have hQ0 : 0 < Q := by
    by_contra hh
    nlinarith [not_lt.1 hh]
  have h1 := exp_le_exp.2 (neg_le_neg (log_le_of_sum hQ0 hy h))
  rwa [← log_inv, exp_log (by positivity), ← eq_inv_of_mul_eq_one_left hQ] at h1

theorem le_exp_neg_of_sum {y L Q : ℝ} (hL : 0 < L) (hQ : L * Q = 1) (hy : 0 ≤ y) (hy' : y ≤ 4)
    (h : ((∑ k ∈ range 10, (y / 4) ^ k / k.factorial) + (y / 4) ^ 10 * (10 + 1) /
      ((10 : ℕ).factorial * 10)) ^ 4 ≤ Q) : L ≤ exp (-y) := by
  have hQ0 : 0 < Q := by
    by_contra hh
    nlinarith [not_lt.1 hh]
  have h1 := exp_le_exp.2 (neg_le_neg (le_log_of_sum hQ0 hy hy' h))
  rwa [← log_inv, exp_log (by positivity), ← eq_inv_of_mul_eq_one_left hQ] at h1

/-- The decay needed on the right part of the outer arc. -/
noncomputable def room' (n s δ : ℝ) : ℝ := log (3 / (n * s)) + max 0 (2 * log (n * δ / 5))

/-- The bounds for all factors with `n = A`. -/
def Far (A B : ℕ) (G e t s : ℝ) : Prop :=
  (∀ θ, t ≤ A * θ → θ ≤ π / 2 →
    G * A + 1 / 2 * log A + e + 2 * log (0.6 * θ / s) ≤ gain A B s θ) ∧
  ∀ δ, 0 < δ → δ ≤ π / 2 →
    G * A + 1 / 2 * log A + e + room' A s δ ≤ gain A B s (π - δ)

theorem sum_far_le {A B : ℕ} {s w0 E1 E3 m1 m3 : ℝ} (hA : 0 < A) (hs : 0 < s) (hw0 : 0.6 ≤ w0)
    (hw : w0 ≤ B * s) (hE1 : exp (-(2 * w0)) ≤ E1) (hE3 : exp (-(6 * w0)) ≤ E3)
    (hm1 : meanExp (A * s) ≤ m1) (hm3 : meanExp (3 * (A * s)) ≤ m3) (θ : ℝ) :
    ∑ i ∈ range A, ell s θ (zz i + B) ≤ A * (2 * E1 * m1 + 0.76 * E3 * m3) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hm : ∀ x : ℝ, 0 < x → 0 ≤ meanExp x := fun x hx => by
    rw [meanExp]
    exact div_nonneg (by rw [sub_nonneg, ← exp_zero]; exact exp_le_exp.2 (by linarith)) (by positivity)
  have h1 : ∀ i ∈ range A, ell s θ (zz i + B) ≤ Lc (B * s + zz i * s) := fun i _ => by
    have h := ell_le_Lc (σ := s) (r := zz i + B) (θ := θ) (by have := zz_pos i; positivity)
    rwa [add_mul, add_comm (zz i * s)] at h
  refine (sum_le_sum h1).trans ((sum_Lc_le hA hs hw0 hw (by positivity) le_rfl).trans ?_)
  have := hm (A * s) (by positivity)
  have := hm (3 * (A * s)) (by positivity)
  have h2 := (exp_pos (-(2 * w0))).trans_le hE1
  have h3 := (exp_pos (-(6 * w0))).trans_le hE3
  gcongr

theorem far_of_cell {A B : ℕ} {s w0 E1 E3 m1 m3 P c e t G : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hP : 0 < P) (h : OuterBound A P c e t s) (hw0 : 0.6 ≤ w0) (hw : w0 ≤ B * s)
    (hE1 : exp (-(2 * w0)) ≤ E1) (hE3 : exp (-(6 * w0)) ≤ E3)
    (hm1 : meanExp (A * s) ≤ m1) (hm3 : meanExp (3 * (A * s)) ≤ m3)
    (hc : 2 * E1 * m1 + 0.76 * E3 * m3 + G ≤ c) : Far A B G e t s := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h1 := sum_far_le hA hs hw0 hw hE1 hE3 hm1 hm3
  have h2 := mul_le_mul_of_nonneg_right hc hA'.le
  refine ⟨fun θ h3 h4 => ?_, fun δ h3 h4 => ?_⟩
  · rw [gain_eq]
    linarith [h.1 θ h3 h4, h1 θ]
  · rw [gain_eq]
    have h5 := h.2 δ h3 h4
    have e1 : room A P s δ = room' A s δ := by
      rw [room, room', ← log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
    rw [e1] at h5
    linarith [h1 (π - δ)]

end BBKQProductMonotonicity
