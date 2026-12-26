import Mathlib
import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

set_option autoImplicit false

namespace FlatTorusUnstable

lemma cos_int (a : ℝ) (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (a + t * n)) =
      if n = 0 then Real.cos (2 * Real.pi * a) else 0 := by
  split_ifs with h
  · simp [h]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    have hc : 2 * Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hn
    have e : (fun t : ℝ => Real.cos (2 * Real.pi * (a + t * n))) =
        fun t => Real.cos ((2 * Real.pi * n) * t + 2 * Real.pi * a) := by
      funext t
      congr 1
      ring
    rw [e, intervalIntegral.integral_comp_mul_add (fun s => Real.cos s) hc, integral_cos]
    have : 2 * Real.pi * (n : ℝ) * 1 + 2 * Real.pi * a = 2 * Real.pi * a + n * (2 * Real.pi) := by
      ring
    rw [this, Real.sin_add_int_mul_two_pi]
    simp

lemma avg_family (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    average (family m N) x v =
      (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0
        then Real.cos (2 * Real.pi * x (Fin.castAdd 2 i)) else 0) +
      Real.exp (-((N : ℝ)^2)) *
        (if (N : ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 then
          Real.cos (2 * Real.pi * ((N : ℝ) * x (Fin.castSucc (Fin.last m)) + x (Fin.last (m+1))))
        else 0) := by
  unfold average family
  rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum,
    intervalIntegral.integral_const_mul]
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => cos_int _ _
    · congr 1
      rw [← cos_int]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only
      congr 1
      push_cast
      ring
  · intro i _
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- the optimal direction -/
def opt (m N : ℕ) : Direction (m+2) :=
  fun j => if j = Fin.castSucc (Fin.last m) then 1 else if j = Fin.last (m+1) then -(N : ℤ) else 0

lemma ne1 (m : ℕ) : Fin.last (m+1) ≠ Fin.castSucc (Fin.last m) := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma opt_a (m N : ℕ) : opt m N (Fin.castSucc (Fin.last m)) = 1 := by simp [opt]

lemma opt_b (m N : ℕ) : opt m N (Fin.last (m+1)) = -(N : ℤ) := by
  simp [opt, ne1 m]

lemma opt_c (m N : ℕ) (i : Fin m) : opt m N (Fin.castAdd 2 i) = 0 := by
  have h1 : Fin.castAdd 2 i ≠ Fin.castSucc (Fin.last m) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have h2 : Fin.castAdd 2 i ≠ Fin.last (m+1) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  simp [opt, h1, h2]

lemma sum_split (m : ℕ) (g : Fin (m+2) → ℝ) :
    ∑ j, g j = (∑ i : Fin m, g (Fin.castAdd 2 i)) + g (Fin.castSucc (Fin.last m)) +
      g (Fin.last (m+1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

lemma avg_opt (m N : ℕ) : average (family m N) 0 (opt m N) = (m : ℝ) + Real.exp (-((N : ℝ)^2)) := by
  rw [avg_family]
  simp [opt_a, opt_b, opt_c]

lemma term_le (p : Prop) [Decidable p] (a : ℝ) : |if p then Real.cos a else 0| ≤ 1 := by
  split_ifs
  · exact Real.abs_cos_le_one a
  · simp

lemma avg_le (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    |average (family m N) x v| ≤ (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1 : ℝ) else 0) +
      Real.exp (-((N : ℝ)^2)) *
        (if (N : ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 then 1 else 0) := by
  rw [avg_family]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact Real.abs_cos_le_one _
    · simp
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    split_ifs
    · exact Real.abs_cos_le_one _
    · simp

lemma avg_le' (m N : ℕ) (x : Coordinates (m+2)) (v : Direction (m+2)) :
    |average (family m N) x v| ≤ (m : ℝ) + Real.exp (-((N : ℝ)^2)) := by
  refine (avg_le m N x v).trans (add_le_add ?_ ?_)
  · refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
    split_ifs <;> norm_num
  · refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    split_ifs <;> norm_num

end FlatTorusUnstable

open FlatTorusUnstable in
theorem solution (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let f := family m N
    (∃ x : Coordinates (m+2), ∃ v : Direction (m+2), Primitive v ∧
      Maximizes f x v ∧ |average f x v|=(m : ℝ)+Real.exp (-((N : ℝ)^2)) ∧
      length v=Real.sqrt (1+(N : ℝ)^2)) ∧
    (∀ x : Coordinates (m+2), ∀ v : Direction (m+2), Primitive v → Maximizes f x v →
      Real.sqrt (1+(N : ℝ)^2) ≤ length v) := by
  intro f
  have hE : 0 < Real.exp (-((N : ℝ)^2)) := Real.exp_pos _
  have hopt : |average f 0 (opt m N)| = (m : ℝ) + Real.exp (-((N : ℝ)^2)) := by
    rw [avg_opt, abs_of_pos (by positivity)]
  have hne : opt m N ≠ 0 := by
    intro h
    have := congrFun h (Fin.castSucc (Fin.last m))
    rw [opt_a] at this
    simp at this
  constructor
  · refine ⟨0, opt m N, ⟨hne, ?_⟩, ⟨hne, ?_⟩, hopt, ?_⟩
    · intro g hg
      have := hg (Fin.castSucc (Fin.last m))
      rw [opt_a] at this
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one this)
    · intro y w _
      rw [hopt]
      exact avg_le' m N y w
    · unfold length
      rw [sum_split]
      simp [opt_a, opt_b, opt_c]
  · intro x v hv hmax
    have h1 := (hmax.2 0 (opt m N) hne)
    rw [hopt] at h1
    have h2 := h1.trans (avg_le m N x v)
    have hs : (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1 : ℝ) else 0) ≤ m := by
      refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
      split_ifs <;> norm_num
    have hr : (N : ℤ) * v (Fin.castSucc (Fin.last m)) + v (Fin.last (m+1)) = 0 := by
      by_contra h
      rw [if_neg h] at h2
      linarith
    rw [if_pos hr] at h2
    have hz : ∀ i : Fin m, v (Fin.castAdd 2 i) = 0 := by
      intro i
      by_contra h
      have : (∑ i : Fin m, if v (Fin.castAdd 2 i) = 0 then (1 : ℝ) else 0) <
          ∑ i : Fin m, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · split_ifs <;> norm_num
        · rw [if_neg h]; norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      linarith
    have hb : v (Fin.last (m+1)) = -((N : ℤ) * v (Fin.castSucc (Fin.last m))) := by linarith
    have ha : v (Fin.castSucc (Fin.last m)) ≠ 0 := by
      intro h
      apply hv.1
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hb, h]; simp
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [h]; rfl
        · exact hz j
    unfold length
    apply Real.sqrt_le_sqrt
    rw [sum_split, hb]
    simp only [hz]
    have h3 : (1 : ℝ) ≤ (v (Fin.castSucc (Fin.last m)) : ℝ)^2 := by
      have : (1 : ℤ) ≤ (v (Fin.castSucc (Fin.last m)))^2 := by
        have := sq_pos_of_ne_zero ha
        omega
      exact_mod_cast this
    push_cast
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_add]
    nlinarith [sq_nonneg (N : ℝ)]
