import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intersecting shadow thresholds: growth of binomial coefficients
-/

namespace IntersectingShadowThreshold

open Finset Filter Topology Asymptotics

lemma choose_isLittleO {i s : ℕ} (h : i < s) :
    (fun n : ℕ => (n.choose i : ℝ)) =o[atTop] fun n : ℕ => (n.choose s : ℝ) := by
  have h1 := (isTheta_choose i).isBigO
  have h2 := (isTheta_choose s).symm.isBigO
  have h3 : (fun n : ℕ => (n : ℝ) ^ i) =o[atTop] fun n : ℕ => (n : ℝ) ^ s :=
    (isLittleO_pow_pow_atTop_of_lt h).comp_tendsto tendsto_natCast_atTop_atTop
  exact (h1.trans_isLittleO h3).trans_isBigO h2

/-- Number of subsets of `[n]` with fewer than `s` elements. -/
def low (s n : ℕ) : ℕ := ∑ i ∈ range s, n.choose i

lemma low_div_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ => (low s n : ℝ) / n.choose s) atTop (𝓝 0) := by
  have h : (fun n : ℕ => ∑ i ∈ range s, (n.choose i : ℝ)) =o[atTop]
      fun n : ℕ => (n.choose s : ℝ) :=
    IsLittleO.fun_sum fun i hi => choose_isLittleO (mem_range.1 hi)
  simpa [low] using h.tendsto_div_nhds_zero

lemma choose_sub_le (q c n : ℕ) (hc : c ≤ n) :
    n.choose (q + 1) ≤ (n - c).choose (q + 1) + c * n.choose q := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := ih (by omega)
    obtain ⟨e, he⟩ : ∃ e, n - c = e + 1 := ⟨n - c - 1, by omega⟩
    have h2 : n - (c + 1) = e := by omega
    rw [he, Nat.choose_succ_succ] at h1
    have h3 : e.choose q ≤ n.choose q := Nat.choose_le_choose _ (by omega)
    rw [h2, Nat.add_mul]
    simp only [Nat.succ_eq_add_one] at h1
    omega

lemma choose_sub_div_tendsto (q c : ℕ) :
    Tendsto (fun n : ℕ => ((n - c).choose q : ℝ) / n.choose q) atTop (𝓝 1) := by
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n.choose q := by
    filter_upwards [eventually_ge_atTop q] with n hn
    exact_mod_cast Nat.choose_pos hn
  obtain _ | q := q
  · refine tendsto_const_nhds.congr fun n => ?_
    simp
  · have h0 : Tendsto (fun n : ℕ => 1 - (c : ℝ) * ((n.choose q : ℝ) / n.choose (q + 1)))
        atTop (𝓝 1) := by
      have := ((choose_isLittleO (Nat.lt_succ_self q)).tendsto_div_nhds_zero.const_mul
        (c : ℝ)).const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos, eventually_ge_atTop c] with n hn hc
      have h : (n.choose (q + 1) : ℝ) ≤ (n - c).choose (q + 1) + c * n.choose q := by
        exact_mod_cast choose_sub_le q c n hc
      rw [le_div_iff₀ hn, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
      linarith
    · filter_upwards with n
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)

lemma choose_tendsto_atTop {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ => (n.choose s : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  refine tendsto_atTop_mono' atTop ?_ (tendsto_sub_atTop_nat (s - 1))
  filter_upwards [eventually_ge_atTop s] with n hn
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear ih hn
    induction c with
    | zero => simp
    | succ c ih =>
      have h1 : s + 1 + (c + 1) - (s + 1 - 1) = (s + 1 + c - (s + 1 - 1)) + 1 := by omega
      have h2 : 0 < (s + 1 + c).choose s := Nat.choose_pos (by omega)
      rw [h1, show s + 1 + (c + 1) = (s + 1 + c) + 1 by ring, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] at *
      omega

/-- The final comparison in Section 5. -/
lemma eventually_payment {a a' : ℝ} (ha0 : 0 ≤ a) (ha : a < a') (b : ℝ) (q c : ℕ) :
    ∀ᶠ n : ℕ in atTop, a * (n - 1).choose q + b * low q n ≤ a' * (n - c).choose q := by
  have h1 := (choose_sub_div_tendsto q c).const_mul a'
  have h2 := ((low_div_tendsto q).const_mul b).const_add a
  rw [mul_one] at h1
  rw [mul_zero, add_zero] at h2
  filter_upwards [h2.eventually_lt h1 ha, eventually_ge_atTop q] with n hn hq
  have hpos : (0 : ℝ) < n.choose q := by exact_mod_cast Nat.choose_pos hq
  have h3 : ((n - 1).choose q : ℝ) ≤ n.choose q := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 ha0
  have h5 := mul_lt_mul_of_pos_right hn hpos
  have e1 : (a + b * ((low q n : ℝ) / n.choose q)) * n.choose q = a * n.choose q + b * low q n := by
    field_simp
  have e2 : a' * (((n - c).choose q : ℝ) / n.choose q) * n.choose q = a' * (n - c).choose q := by
    field_simp
  rw [e1, e2] at h5
  linarith

lemma eventually_low {a : ℝ} (ha : 0 < a) (b : ℝ) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, b * low s n ≤ a * n.choose s := by
  have h1 := (low_div_tendsto s).const_mul b
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const ha, eventually_ge_atTop s] with n hn hq
  have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hq
  rw [← mul_div_assoc, div_lt_iff₀ hpos] at hn
  exact hn.le

end IntersectingShadowThreshold
