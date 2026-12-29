import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Words with prescribed multiplicities

A word with letter `a` occurring `r a` times is weighted by the product of the frequencies of its
letters.  Comparison with independent letters gives an exponential bound for the number of words
that hit a prescribed family of sets of letters too often.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

variable {A : Type*} [Fintype A] {n : ℕ}

/-- The words of length `n` in which `a` occurs `r a` times. -/
noncomputable def Wd' (n : ℕ) (r : A → ℕ) : Finset (Fin n → A) :=
  univ.filter fun w => ∀ a, (univ.filter fun t => w t = a).card = r a

theorem weight_eq {r : A → ℕ} {w : Fin n → A} (hw : w ∈ Wd' n r) (p : A → ℝ) :
    ∏ t, p (w t) = ∏ a, p a ^ r a := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := w) fun _ _ => mem_univ _]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], prod_const, (mem_filter.1 hw).2 a]

/-- The number of words, weighted. -/
theorem words_le {r : A → ℕ} (hr : ∑ a, r a = n) :
    ((Wd' n r).card : ℝ) * ∏ a, ((r a : ℝ) / n) ^ r a ≤ 1 := by
  have h1 : ((Wd' n r).card : ℝ) * ∏ a, ((r a : ℝ) / n) ^ r a =
      ∑ w ∈ Wd' n r, ∏ t, (r (w t) : ℝ) / n := by
    rw [sum_congr rfl fun w hw => weight_eq hw fun a => (r a : ℝ) / n, sum_const, nsmul_eq_mul]
  rw [h1]
  calc _ ≤ ∑ w : Fin n → A, ∏ t, (r (w t) : ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => by
          positivity
    _ = ∏ _t : Fin n, ∑ a, (r a : ℝ) / n := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ 1 := by
        refine Finset.prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun t _ => ?_
        rw [← sum_div, div_le_one (by exact_mod_cast t.pos), ← hr]; push_cast; exact le_rfl

theorem exp_sub_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := θ) (by rwa [abs_of_nonneg h0])
  have := (abs_le.1 this).2; linarith

/-- The words with at least `c` letters in the prescribed sets. -/
noncomputable def Tl (n : ℕ) (r : A → ℕ) (J : Fin n → Finset A) (c : ℝ) : Finset (Fin n → A) :=
  (Wd' n r).filter fun w => c ≤ (univ.filter fun t => w t ∈ J t).card

/-- The number of words with too many letters in the prescribed sets. -/
theorem word_tail {r : A → ℕ} (hr : ∑ a, r a = n) (J : Fin n → Finset A) {ρ δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hρ : ρ ≤ 1) (hρ0 : 0 ≤ ρ)
    (hJ : ∀ t, ∑ a ∈ J t, (r a : ℝ) ≤ ρ * n) :
    ((Tl n r J ((ρ + δ) * n)).card : ℝ) *
      ∏ a, ((r a : ℝ) / n) ^ r a ≤ Real.exp (-(δ ^ 2 / 4) * n) := by
  set B := Tl n r J ((ρ + δ) * n)
  set θ := δ / 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  set q : Fin n → A → ℝ := fun t a => (r a : ℝ) / n * Real.exp (if a ∈ J t then θ else 0) with hq
  have hq0 : ∀ t a, 0 ≤ q t a := fun t a => mul_nonneg (by positivity) (Real.exp_pos _).le
  have h1 : ∀ w ∈ B, (∏ a, ((r a : ℝ) / n) ^ r a) * Real.exp (θ * ((ρ + δ) * n)) ≤
      ∏ t, q t (w t) := by
    intro w hw
    obtain ⟨hw, h2⟩ := mem_filter.1 hw
    rw [prod_mul_distrib, weight_eq hw fun a => (r a : ℝ) / n, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg fun _ _ => by positivity)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hθ0
  have h2 : ∑ w ∈ B, ∏ t, q t (w t) ≤ Real.exp ((θ + θ ^ 2) * ρ * n) := by
    calc _ ≤ ∑ w : Fin n → A, ∏ t, q t (w t) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => hq0 _ _
      _ = ∏ t, ∑ a, q t a := by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ _t : Fin n, Real.exp ((θ + θ ^ 2) * ρ) := by
          refine Finset.prod_le_prod₀ (fun t _ => sum_nonneg fun a _ => hq0 t a) fun t _ => ?_
          have hn : (0 : ℝ) < n := by exact_mod_cast t.pos
          have e1 : ∀ a, q t a = (r a : ℝ) / n + (Real.exp θ - 1) / n * if a ∈ J t then (r a : ℝ) else 0 := by
            intro a; simp only [hq]; split_ifs
            · ring
            · simp
          rw [sum_congr rfl fun a _ => e1 a, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_div]
          have e2 : (∑ a, (r a : ℝ)) = n := by rw [← hr]; push_cast; rfl
          have e3 : univ.filter (fun a => a ∈ J t) = J t := by ext; simp
          rw [e2, e3, div_self hn.ne']
          have e4 := hJ t
          have e5 := exp_sub_le hθ0 hθ1
          have e6 : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
          have e7 : (Real.exp θ - 1) / n * ∑ a ∈ J t, (r a : ℝ) ≤ (θ + θ ^ 2) * ρ := by
            calc _ ≤ (Real.exp θ - 1) / n * (ρ * n) := by gcongr
              _ = (Real.exp θ - 1) * ρ := by field_simp
              _ ≤ _ := by gcongr
          linarith [Real.add_one_le_exp ((θ + θ ^ 2) * ρ)]
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf
  have h3 := (sum_le_sum h1).trans h2
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h3
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have h4 : (θ + θ ^ 2) * ρ - θ * (ρ + δ) ≤ -(δ ^ 2 / 4) := by
    have : θ ^ 2 * ρ ≤ θ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hρ
    rw [hθ] at this ⊢; nlinarith
  calc _ = ((θ + θ ^ 2) * ρ - θ * (ρ + δ)) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)

end BksSkewNormality
