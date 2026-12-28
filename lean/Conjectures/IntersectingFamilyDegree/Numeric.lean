import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Binomial coefficient estimates

Ratios of binomial coefficients with the same top parameter, in the form used in Sections 5 and 6
of the written proof.
-/

open Finset

namespace IntersectingFamilyDegree

/-- One step of the product formula for the ratio in display (9). -/
lemma choose_ratio_prod (x u : ℕ) (r t : ℕ) (ht : 1 ≤ t) (hx : x + 1 = u + r + t) :
    ((x.choose u : ℕ) : ℝ) = x.choose (u + r) * ∏ i ∈ range r, ((u + 1 + i : ℝ) / (t + i)) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have h1 := ih (t + 1) (by omega) (by omega)
    have h2 := Nat.choose_succ_right_eq x (u + r)
    have h3 : x - (u + r) = t := by omega
    rw [h3] at h2
    have h2' : (x.choose (u + r + 1) : ℝ) * (u + r + 1) = x.choose (u + r) * t := by
      exact_mod_cast h2
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have h4 : (x.choose (u + r) : ℝ) = x.choose (u + r + 1) * ((u + r + 1) / t) := by
      field_simp
      linarith
    rw [h1, h4, ← add_assoc, mul_assoc]
    congr 1
    -- both products are quotients with shifted denominators
    have key : ∀ r : ℕ, ((u + r + 1 : ℝ) / t) * ∏ i ∈ range r, ((u + 1 + i : ℝ) / ((t + 1 : ℕ) + i))
        = ∏ i ∈ range (r + 1), ((u + 1 + i : ℝ) / (t + i)) := by
      intro r
      rw [prod_div_distrib, prod_div_distrib, prod_range_succ (fun i : ℕ => (u + 1 + i : ℝ)),
        prod_range_succ' (fun i : ℕ => (t + i : ℝ))]
      have e : ∏ i ∈ range r, (((t + 1 : ℕ) : ℝ) + i) = ∏ i ∈ range r, ((t : ℝ) + (i + 1 : ℕ)) :=
        prod_congr rfl fun i _ => by push_cast; ring
      rw [e]
      have : ∏ i ∈ range r, ((t : ℝ) + (i + 1 : ℕ)) ≠ 0 :=
        prod_ne_zero_iff.2 fun i _ => by positivity
      push_cast at this ⊢
      field_simp
      ring
    exact key r

/-- The ratio exceeds one by at least a Bernoulli term. -/
lemma choose_ratio_bernoulli (x u r t Q : ℕ) (ht : 1 ≤ t) (hx : x + 1 = u + r + t)
    (hQ : t + Q ≤ u + 1) :
    (x.choose (u + r) : ℝ) * (1 + r * (Q / (u + r + 1))) ≤ x.choose u := by
  rw [choose_ratio_prod x u r t ht hx]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hQ' : (t : ℝ) + Q ≤ u + 1 := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) ≤ Q / (u + r + 1) := by positivity
  calc (1 : ℝ) + r * (Q / (u + r + 1)) ≤ (1 + Q / (u + r + 1)) ^ r :=
        one_add_mul_le_pow (by linarith) r
    _ = ∏ _i ∈ range r, (1 + Q / (u + r + 1) : ℝ) := by simp
    _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
        have hi' : (i : ℝ) ≤ r := by exact_mod_cast (mem_range.1 hi).le
        rw [le_div_iff₀ (by positivity)]
        have : (Q : ℝ) / (u + r + 1) * (t + i) ≤ Q := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg Q : (0:ℝ) ≤ Q)])
            (Nat.cast_nonneg _)
        nlinarith

/-- The first two factors of the ratio. -/
lemma choose_ratio_sq (x u r t : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t) (hx : x + 1 = u + r + t)
    (hQ : t ≤ u + 1) :
    (x.choose (u + r) : ℝ) * ((u + 1) / (t + 1)) ^ 2 ≤ x.choose u := by
  rw [choose_ratio_prod x u r t ht hx]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hQ' : (t : ℝ) ≤ u + 1 := by exact_mod_cast hQ
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [prod_range_succ', prod_range_succ']
  have h1 : (1 : ℝ) ≤ ∏ i ∈ range s, ((u + 1 + (i + 1 + 1 : ℕ) : ℝ) / (t + (i + 1 + 1 : ℕ))) := by
    refine one_le_prod₀ fun i _ => ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  have h2 : ((u + 1 : ℝ) / (t + 1)) ≤ (u + 1 + (0 + 1 : ℕ)) / (t + (0 + 1 : ℕ)) := by
    push_cast
    gcongr
    linarith
  have h3 : ((u + 1 : ℝ) / (t + 1)) ≤ (u + 1 + (0 : ℕ)) / (t + (0 : ℕ)) := by
    push_cast
    rw [add_zero, add_zero]
    gcongr
    linarith
  have h0 : (0 : ℝ) ≤ (u + 1) / (t + 1) := by positivity
  calc ((u + 1 : ℝ) / (t + 1)) ^ 2 = 1 * ((u + 1) / (t + 1)) * ((u + 1) / (t + 1)) := by ring
    _ ≤ _ := by gcongr

/-- `(w+r choose w) ≥ 2 ^ r` for `r ≤ w`. -/
lemma two_pow_le_choose (w r : ℕ) (h : r ≤ w) : 2 ^ r ≤ (w + r).choose w := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := Nat.add_one_mul_choose_eq (w + r) r
    rw [Nat.choose_symm_add] at h1
    rw [Nat.choose_symm_add, ← add_assoc]
    have h3 : 2 * (r + 1) ≤ w + r + 1 := by omega
    
    have h4 : 2 * (r + 1) * (w + r).choose r ≤ (w + r + 1).choose (r + 1) * (r + 1) := by
      rw [← h2]; exact Nat.mul_le_mul_right _ h3
    rw [pow_succ]
    nlinarith

/-- Lowering the top parameter by `r` costs at most a factor `c ^ r`. -/
lemma choose_top_le (N w c r : ℕ) (h : N ≤ c * (N - w - r + 1)) (hr : w + r ≤ N) :
    N.choose w ≤ c ^ r * (N - r).choose w := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (h.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
    obtain ⟨M, hM⟩ : ∃ M, N - r = M + 1 := ⟨N - r - 1, by omega⟩
    rw [hM] at h1
    rw [show N - (r + 1) = M by omega]
    have h2 := Nat.choose_mul_succ_eq M w
    have h3 : M + 1 ≤ c * (M + 1 - w) := by
      refine le_trans (by omega) (h.trans (Nat.mul_le_mul_left _ (by omega)))
    have h4 : (M + 1).choose w ≤ c * M.choose w := by
      have hp : 0 < M + 1 - w := by omega
      refine Nat.le_of_mul_le_mul_right ?_ hp
      rw [← h2]
      calc M.choose w * (M + 1) ≤ M.choose w * (c * (M + 1 - w)) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    calc N.choose w ≤ c ^ r * (M + 1).choose w := h1
      _ ≤ c ^ r * (c * M.choose w) := Nat.mul_le_mul_left _ h4
      _ = _ := by rw [pow_succ]; ring

/-- `log u ≤ 2 √u`. -/
lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hu)
  rw [Real.log_sqrt hu.le] at h
  linarith

end IntersectingFamilyDegree
