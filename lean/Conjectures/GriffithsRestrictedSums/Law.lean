import Conjectures.GriffithsRestrictedSums.Average
import Conjectures.GriffithsRestrictedSums.Core

/-!
# The random offset law

An offset has a type, uniform among `K` types. Type zero gives a uniform value in `{1, ..., Λ}`;
every other type gives a value close to `Λ`. This file writes the expected fraction `g` as an
average over types and bounds the variance of the number of indices of type zero.
-/

namespace GriffithsRestrictedSums

open Finset

/-- The offset attached to a type and a uniform value. -/
def wt (K q Λ : ℕ) (a : Fin K × Fin Λ) : ℕ :=
  if (a.1 : ℕ) = 0 then a.2 + 1 else Λ + a.2 % q

lemma wt_pos (K q Λ : ℕ) (a : Fin K × Fin Λ) : 0 < wt K q Λ a := by
  have := a.2.pos
  unfold wt; split_ifs <;> omega

/-- The indices of type zero. -/
def piv {K s : ℕ} (t : Fin s → Fin K) : Finset (Fin s) := univ.filter fun i => (t i : ℕ) = 0

lemma g_wt (K q Λ s : ℕ) :
    g (wt K q Λ) s = (∑ t : Fin s → Fin K, frac (piv t) q Λ) / (K : ℝ) ^ s := by
  have h1 : ∑ ω : Fin s → Fin K × Fin Λ, (V (wt K q Λ ∘ ω) univ : ℝ) =
      ∑ t : Fin s → Fin K, ∑ y : Fin s → Fin Λ,
        (V (fun i => off (piv t) q Λ i (y i)) univ : ℝ) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Fin K)
      (fun _ => Fin Λ)) _ _ fun ω => ?_
    congr 2
    funext i
    have h : i ∈ piv (fun i => (ω i).1) ↔ ((ω i).1 : ℕ) = 0 := by simp [piv]
    exact ite_congr (propext h.symm) (fun _ => rfl) fun _ => rfl
  unfold g frac
  rw [h1, ← sum_div, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    div_div]
  push_cast
  congr 1; ring

section var

variable {α : Type*} [Fintype α] (c : α → ℝ)

lemma sum_cons (s : ℕ) (f : (Fin (s + 1) → α) → ℝ) :
    ∑ t, f t = ∑ a, ∑ t : Fin s → α, f (Fin.cons a t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

lemma sum_centered (hc : ∑ a, c a = 0) (s : ℕ) : ∑ t : Fin s → α, ∑ i, c (t i) = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib, ih, sum_const,
      ← smul_sum, hc, smul_zero, add_zero]

lemma sum_sq_centered (hc : ∑ a, c a = 0) (s : ℕ) :
    (∑ t : Fin s → α, (∑ i, c (t i)) ^ 2) * Fintype.card α =
      s * (Fintype.card α : ℝ) ^ s * ∑ a, c a ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_cons]
    have h1 : ∀ a, ∑ t : Fin s → α, (∑ i, c (Fin.cons (α := fun _ => α) a t i)) ^ 2 =
        (Fintype.card α : ℝ) ^ s * c a ^ 2 + ∑ t : Fin s → α, (∑ i, c (t i)) ^ 2 := by
      intro a
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, sum_add_distrib,
        ← mul_sum, sum_centered c hc s, mul_zero, add_zero, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    simp only [h1, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [add_mul, mul_assoc (Fintype.card α : ℝ), ih]
    push_cast; ring

end var

/-- The second moment of the number of indices of type zero. -/
lemma sum_piv_var {K : ℕ} (hK : 0 < K) (s : ℕ) :
    ∑ t : Fin s → Fin K, (((piv t).card : ℝ) - s / K) ^ 2 ≤ (K : ℝ) ^ s * (s / K) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set c : Fin K → ℝ := fun a => (if (a : ℕ) = 0 then 1 else 0) - 1 / K
  have h0 : ∑ a : Fin K, (if (a : ℕ) = 0 then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single ⟨0, hK⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h => hb (Fin.ext h)
    · intro h; exact absurd (mem_univ _) h
  have hc : ∑ a, c a = 0 := by
    simp only [c, sum_sub_distrib, h0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hc2 : ∑ a, c a ^ 2 ≤ 1 := by
    have : ∀ a, c a ^ 2 = (if (a : ℕ) = 0 then (1 : ℝ) else 0) - 1 / K * c a -
        1 / K * (if (a : ℕ) = 0 then (1 : ℝ) else 0) := by
      intro a; simp only [c]; split_ifs <;> ring
    simp only [this, sum_sub_distrib, ← mul_sum, h0, hc]
    have : 0 < 1 / (K : ℝ) := by positivity
    linarith
  have h1 : ∀ t : Fin s → Fin K, ((piv t).card : ℝ) - s / K = ∑ i, c (t i) := by
    intro t
    simp only [c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, piv,
      card_filter]
    push_cast; ring
  have h2 := sum_sq_centered c hc s
  rw [Fintype.card_fin] at h2
  simp only [h1]
  rw [mul_div_assoc', le_div_iff₀ hK', h2, mul_comm (s : ℝ)]
  exact mul_le_of_le_one_right (by positivity) hc2

lemma frac_nonneg {s : ℕ} (P : Finset (Fin s)) (q Λ : ℕ) : 0 ≤ frac P q Λ := by
  unfold frac; positivity

lemma frac_le_one {s : ℕ} (P : Finset (Fin s)) (q : ℕ) {Λ : ℕ} (hΛ : 0 < Λ) :
    frac P q Λ ≤ 1 := by
  unfold frac
  rw [div_le_one (by positivity)]
  refine (sum_le_card_nsmul _ _ (2 ^ s : ℝ) fun ω _ => ?_).trans (le_of_eq ?_)
  · have : V (fun i => off P q Λ i (ω i)) univ ≤ 2 ^ s := by
      unfold V
      refine card_image_le.trans ?_
      simp
    exact_mod_cast this
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl

/-- If the expected fraction is close to `G` when the number of indices of type zero is typical,
then the average over types is close to `G`. -/
lemma g_close {K q Λ s : ℕ} (hK : 0 < K) (hΛ : 0 < Λ) (hs : 0 < s) {G ε : ℝ} (hG0 : 0 ≤ G)
    (hG1 : G ≤ 1) (hε : 0 ≤ ε)
    (h : ∀ P : Finset (Fin s), |(P.card : ℝ) - s / K| ≤ s / K / 2 → |frac P q Λ - G| ≤ ε) :
    |g (wt K q Λ) s - G| ≤ ε + 4 * (K / s) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set μ : ℝ := s / K
  have hμ : 0 < μ := by positivity
  have key : ∀ t : Fin s → Fin K,
      |frac (piv t) q Λ - G| ≤ ε + 4 / μ ^ 2 * (((piv t).card : ℝ) - μ) ^ 2 := by
    intro t
    by_cases ht : |((piv t).card : ℝ) - μ| ≤ μ / 2
    · exact (h _ ht).trans (le_add_of_nonneg_right (by positivity))
    · push Not at ht
      have h1 : |frac (piv t) q Λ - G| ≤ 1 := by
        have a1 := frac_nonneg (piv t) q Λ
        have a2 := frac_le_one (piv t) q hΛ
        rw [abs_le]; constructor <;> linarith
      have h2 : (μ / 2) ^ 2 ≤ (((piv t).card : ℝ) - μ) ^ 2 := by
        rw [← sq_abs (((piv t).card : ℝ) - μ)]
        exact pow_le_pow_left₀ (by positivity) ht.le 2
      have h3 : 4 / μ ^ 2 * (μ / 2) ^ 2 = 1 := by field_simp; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 / μ ^ 2)
      linarith
  have h5 : g (wt K q Λ) s - G =
      (∑ t : Fin s → Fin K, (frac (piv t) q Λ - G)) / (K : ℝ) ^ s := by
    rw [g_wt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  rw [h5, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ) ^ s), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => key t).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]
  have h6 := mul_le_mul_of_nonneg_left (sum_piv_var hK s) (by positivity : 0 ≤ 4 / μ ^ 2)
  have h7 : 4 / μ ^ 2 * ((K : ℝ) ^ s * (s / K)) = 4 * (K / s) * (K : ℝ) ^ s := by
    simp only [μ]; field_simp
  rw [h7] at h6
  push_cast
  linarith

end GriffithsRestrictedSums
