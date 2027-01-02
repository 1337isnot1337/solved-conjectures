import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
# The Selberg square over squarefree ideals

This file formalizes the finite algebra of the section "Sifting the large elements" of
`UNIFORM.md`, which `check_uniform.py` tests on 30 instances.

A squarefree integral ideal is modelled by the finite set `E` of its prime ideal factors, drawn
from a type `α` of prime ideals with norms `q P > 1`. Then `N E = ∏_{P ∈ E} q P` (`normS`),
`g E = ∏_{P ∈ E} (q P - 1)` (`gS`), `μ E = (-1)^{#E}` (`muS`) and the ideal lcm `[E, F]` is
`E ∪ F`. The test set `𝒟` is any divisor-closed finite family (`DownClosed`), such as the
squarefree ideals of norm at most `z`, and `G = ∑_{E ∈ 𝒟} 1 / g E` (`bigG`).

* `selberg_quadratic_form`: `∑_{E,F} λ_E λ_F / N[E,F] = ∑_H g H · y_H²` with
  `y_H = ∑_{E ∈ 𝒟, H ∣ E} λ_E / N E`, for arbitrary weights `λ`.
* `selbergLambda` is the choice `y_H = μ H / (G g H)` inverted on `𝒟`; it satisfies
  `selbergLambda_inversion`, `selbergLambda_empty` (`λ_𝒪 = 1`), `selbergLambda_abs_le`
  (`|λ_E| ≤ N E`) and `selbergLambda_main_form` (main form `1 / G`).
* `selberg_sieve_count`: the Selberg square bounds the number of elements lying in no test set
  with `E ≠ 𝒪`, when membership satisfies `x ∈ [E, F] ↔ x ∈ E ∧ x ∈ F` (for the note's sets
  `JE`, ideal intersection is the lcm).
* `selberg_upper_bound`: if every count of a test set `[E, F]` is `W / N[E, F]` up to a relative
  error `δ`, then the sifted count is at most `W / G + δ W ∑_{E,F} N E · N F / N[E, F]`.
* `harmonic_le_bigG`: for `𝒟` the squarefree ideals of norm at most `z` over finitely many prime
  ideals, every finite set of ideals (exponent vectors) of norm at most `z` has reciprocal norm
  sum at most `G`; this is the inequality `G ≥ ∑_{N I ≤ z} 1 / N I` of the note.
-/

noncomputable section

namespace Erdos951Shapiro

open Finset

variable {α : Type*} [DecidableEq α] (q : α → ℝ)

/-- The norm `N E = ∏_{P ∈ E} q P` of the squarefree ideal with prime factors `E`. -/
def normS (E : Finset α) : ℝ := ∏ P ∈ E, q P

/-- `g E = ∏_{P ∈ E} (N P - 1)`. -/
def gS (E : Finset α) : ℝ := ∏ P ∈ E, (q P - 1)

/-- The ideal Möbius function on squarefree ideals. -/
def muS (E : Finset α) : ℝ := (-1) ^ E.card

/-- A divisor-closed family of squarefree ideals. -/
def DownClosed (D : Finset (Finset α)) : Prop := ∀ E ∈ D, ∀ F ⊆ E, F ∈ D

/-- `G = ∑_{E ∈ 𝒟} 1 / g E`. -/
def bigG (D : Finset (Finset α)) : ℝ := ∑ H ∈ D, 1 / gS q H

variable {q}

omit [DecidableEq α] in
theorem normS_eq_sum_gS (C : Finset α) : normS q C = ∑ H ∈ C.powerset, gS q H := by
  unfold normS gS
  rw [← prod_one_add]
  exact prod_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
theorem normS_pos (hq : ∀ P, 1 < q P) (E : Finset α) : 0 < normS q E :=
  prod_pos fun P _ => by linarith [hq P]

omit [DecidableEq α] in
theorem gS_pos (hq : ∀ P, 1 < q P) (E : Finset α) : 0 < gS q E :=
  prod_pos fun P _ => by linarith [hq P]

omit [DecidableEq α] in
theorem muS_sq (E : Finset α) : muS E * muS E = 1 := by
  unfold muS; rw [← pow_add, ← two_mul, pow_mul]; norm_num

omit [DecidableEq α] in
theorem muS_abs (E : Finset α) : |muS E| = 1 := by
  unfold muS; simp

/-- The Selberg quadratic form identity. -/
theorem selberg_quadratic_form (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (hD : DownClosed D)
    (lam : Finset α → ℝ) :
    ∑ E ∈ D, ∑ F ∈ D, lam E * lam F / normS q (E ∪ F) =
      ∑ H ∈ D, gS q H * (∑ E ∈ D with H ⊆ E, lam E / normS q E) ^ 2 := by
  have key : ∀ E ∈ D, ∀ F ∈ D, lam E * lam F / normS q (E ∪ F) =
      ∑ H ∈ D, if H ⊆ E ∧ H ⊆ F then gS q H * (lam E / normS q E) * (lam F / normS q F)
        else 0 := by
    intro E hE F _
    rw [← sum_filter]
    have hfil : D.filter (fun H => H ⊆ E ∧ H ⊆ F) = (E ∩ F).powerset := by
      ext H
      simp only [mem_filter, mem_powerset, subset_inter_iff]
      exact ⟨fun h => h.2, fun h => ⟨hD E hE H h.1, h⟩⟩
    rw [hfil, ← sum_mul, ← sum_mul, ← normS_eq_sum_gS]
    have h1 := normS_pos hq (E ∪ F); have h2 := normS_pos hq E; have h3 := normS_pos hq F
    have hui : normS q (E ∪ F) * normS q (E ∩ F) = normS q E * normS q F :=
      prod_union_inter
    field_simp
    linear_combination (-(lam E * lam F)) * hui
  rw [sum_congr rfl fun E hE => sum_congr rfl fun F hF => key E hE F hF]
  have rhs : ∀ H ∈ D, gS q H * (∑ E ∈ D with H ⊆ E, lam E / normS q E) ^ 2 =
      ∑ E ∈ D, ∑ F ∈ D, if H ⊆ E ∧ H ⊆ F then
        gS q H * (lam E / normS q E) * (lam F / normS q F) else 0 := by
    intro H _
    rw [sq, sum_filter, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun F _ => ?_
    by_cases hE : H ⊆ E <;> by_cases hF : H ⊆ F <;> simp [hE, hF, mul_assoc]
  rw [sum_congr rfl rhs]
  exact (sum_congr rfl fun E _ => sum_comm).trans sum_comm

/-- Alternating sum over the interval `[H, K]` of the subset lattice. -/
theorem sum_interval_muS {H K : Finset α} (hHK : H ⊆ K) :
    ∑ E ∈ K.powerset with H ⊆ E, muS (K \ E) = if K = H then 1 else 0 := by
  have hbij : ∑ E ∈ K.powerset with H ⊆ E, muS (K \ E) =
      ∑ T ∈ (K \ H).powerset, muS T := by
    refine sum_nbij' (fun E => K \ E) (fun T => K \ T) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE ⊢
      exact sdiff_subset_sdiff le_rfl hE.2
    · intro T hT
      simp only [mem_filter, mem_powerset] at hT ⊢
      refine ⟨sdiff_subset, fun x hx => ?_⟩
      rw [mem_sdiff]
      refine ⟨hHK hx, fun hxT => ?_⟩
      have := hT hxT
      rw [mem_sdiff] at this
      exact this.2 hx
    · intro E hE
      simp only [mem_filter, mem_powerset] at hE
      exact Finset.sdiff_sdiff_eq_self hE.1
    · intro T hT
      simp only [mem_powerset] at hT
      exact Finset.sdiff_sdiff_eq_self (fun x hx => (mem_sdiff.mp (hT hx)).1)
    · intro E _; rfl
  rw [hbij]
  have := congrArg (fun z : ℤ => (z : ℝ)) (sum_powerset_neg_one_pow_card (x := K \ H))
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  unfold muS; rw [this]
  have : K \ H = ∅ ↔ K = H := by
    rw [sdiff_eq_empty_iff_subset]; exact ⟨fun h => Subset.antisymm h hHK, fun h => h ▸ le_rfl⟩
  by_cases h : K = H <;> simp [h, this]

variable (q) in
/-- Selberg's choice: `y_H = μ H / (G g H)`. -/
def selbergY (D : Finset (Finset α)) (H : Finset α) : ℝ := muS H / (bigG q D * gS q H)

variable (q) in
/-- Selberg's weights, obtained by Möbius inversion of `y` on `𝒟`:
`λ_E = N E ∑_{K ∈ 𝒟, E ∣ K} μ(K / E) y_K`. -/
def selbergLambda (D : Finset (Finset α)) (E : Finset α) : ℝ :=
  normS q E * ∑ K ∈ D with E ⊆ K, muS (K \ E) * selbergY q D K

omit [DecidableEq α] in
theorem bigG_pos (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (h0 : ∅ ∈ D) :
    0 < bigG q D := by
  unfold bigG
  have : 1 / gS q ∅ ≤ ∑ H ∈ D, 1 / gS q H :=
    single_le_sum (f := fun H => 1 / gS q H) (fun H _ => by have := gS_pos hq H; positivity) h0
  have h1 : 1 / gS q (∅ : Finset α) = 1 := by simp [gS]
  linarith

/-- The inversion `∑_{E ∈ 𝒟, H ∣ E} λ_E / N E = y_H`. -/
theorem selbergLambda_inversion (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (hD : DownClosed D)
    {H : Finset α} (hH : H ∈ D) :
    ∑ E ∈ D with H ⊆ E, selbergLambda q D E / normS q E = selbergY q D H := by
  have hE : ∀ E, selbergLambda q D E / normS q E =
      ∑ K ∈ D with E ⊆ K, muS (K \ E) * selbergY q D K := by
    intro E; unfold selbergLambda; have := normS_pos hq E; field_simp
  simp_rw [hE]
  rw [sum_filter]
  simp_rw [sum_filter, ite_sum_zero]
  rw [sum_comm]
  have : ∀ K ∈ D, (∑ E ∈ D, if H ⊆ E then if E ⊆ K then muS (K \ E) * selbergY q D K else 0
      else 0) = if H ⊆ K then (if K = H then selbergY q D K else 0) else 0 := by
    intro K hK
    by_cases hHK : H ⊆ K
    · simp only [hHK, ↓reduceIte]
      have h2 : (if K = H then selbergY q D K else 0) =
          (∑ E ∈ K.powerset with H ⊆ E, muS (K \ E)) * selbergY q D K := by
        rw [sum_interval_muS hHK]; split_ifs <;> simp
      rw [h2, sum_mul, sum_filter]
      have hsub : K.powerset ⊆ D := fun E hE => hD K hK E (mem_powerset.mp hE)
      have h3 : (∑ E ∈ K.powerset, if H ⊆ E then muS (K \ E) * selbergY q D K else 0) =
          ∑ E ∈ K.powerset, if H ⊆ E then (if E ⊆ K then muS (K \ E) * selbergY q D K else 0)
            else 0 :=
        sum_congr rfl fun E hE => by simp [mem_powerset.mp hE]
      rw [h3]
      symm
      refine sum_subset hsub fun E _ hE => ?_
      rw [mem_powerset] at hE
      simp [hE]
    · simp only [hHK, ↓reduceIte]
      refine sum_eq_zero fun E _ => ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hHK
      · rfl
      · rfl
  rw [sum_congr rfl this]
  rw [sum_eq_single H]
  · simp
  · intro K _ hK; simp [hK]
  · intro h; exact absurd hH h

/-- `λ_𝒪 = 1`. -/
theorem selbergLambda_empty (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (h0 : ∅ ∈ D) :
    selbergLambda q D ∅ = 1 := by
  unfold selbergLambda selbergY
  have hG := bigG_pos hq h0
  simp only [normS, prod_empty, one_mul, empty_subset, filter_true_of_mem, sdiff_empty,
    implies_true]
  have : ∀ K ∈ D, muS K * (muS K / (bigG q D * gS q K)) = (1 / gS q K) / bigG q D := by
    intro K _
    have := gS_pos hq K
    rw [← mul_div_assoc, muS_sq]; field_simp
  rw [sum_congr rfl this, ← sum_div]
  exact div_self hG.ne'

/-- `|λ_E| ≤ N E`. -/
theorem selbergLambda_abs_le (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (h0 : ∅ ∈ D)
    (E : Finset α) : |selbergLambda q D E| ≤ normS q E := by
  unfold selbergLambda
  have hN := normS_pos hq E
  have hG := bigG_pos hq h0
  rw [abs_mul, abs_of_pos hN]
  refine mul_le_of_le_one_right hN.le ?_
  calc |∑ K ∈ D with E ⊆ K, muS (K \ E) * selbergY q D K|
      ≤ ∑ K ∈ D with E ⊆ K, |muS (K \ E) * selbergY q D K| := abs_sum_le_sum_abs _ _
    _ = ∑ K ∈ D with E ⊆ K, (1 / gS q K) / bigG q D := by
        refine sum_congr rfl fun K _ => ?_
        unfold selbergY
        have := gS_pos hq K
        rw [abs_mul, muS_abs, abs_div, muS_abs, abs_of_pos (by positivity)]
        field_simp
    _ ≤ ∑ K ∈ D, (1 / gS q K) / bigG q D :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun K _ _ => by have := gS_pos hq K; positivity
    _ = 1 := by rw [← sum_div]; exact div_self hG.ne'

/-- With Selberg's weights the main quadratic form equals `1 / G`. -/
theorem selbergLambda_main_form (hq : ∀ P, 1 < q P) {D : Finset (Finset α)}
    (hD : DownClosed D) (h0 : ∅ ∈ D) :
    ∑ E ∈ D, ∑ F ∈ D, selbergLambda q D E * selbergLambda q D F / normS q (E ∪ F) =
      1 / bigG q D := by
  rw [selberg_quadratic_form hq hD]
  have hG := bigG_pos hq h0
  rw [sum_congr rfl fun H hH => by rw [selbergLambda_inversion hq hD hH]]
  have : ∀ H ∈ D, gS q H * selbergY q D H ^ 2 = (1 / gS q H) / bigG q D ^ 2 := by
    intro H _
    unfold selbergY
    have := gS_pos hq H
    rw [div_pow, mul_pow, sq (muS H), muS_sq]
    field_simp
  rw [sum_congr rfl this, ← sum_div]
  change bigG q D / bigG q D ^ 2 = 1 / bigG q D
  field_simp

/-- The Selberg square bounds the number of elements in no test set `E ≠ 𝒪`. -/
theorem selberg_sieve_count {β : Type*} (A : Finset β) (mem : Finset α → β → Prop)
    [∀ E x, Decidable (mem E x)] (hmem : ∀ E F x, mem (E ∪ F) x ↔ mem E x ∧ mem F x)
    (hmem0 : ∀ x, mem ∅ x) {D : Finset (Finset α)} (h0 : ∅ ∈ D) (lam : Finset α → ℝ)
    (hlam : lam ∅ = 1) :
    ((A.filter (fun x => ∀ E ∈ D, E ≠ ∅ → ¬ mem E x)).card : ℝ) ≤
      ∑ E ∈ D, ∑ F ∈ D, lam E * lam F * ((A.filter (mem (E ∪ F))).card : ℝ) := by
  classical
  have hpt : ∀ x ∈ A, (if ∀ E ∈ D, E ≠ ∅ → ¬ mem E x then (1 : ℝ) else 0) ≤
      (∑ E ∈ D, if mem E x then lam E else 0) ^ 2 := by
    intro x _
    split_ifs with hx
    · have : (∑ E ∈ D, if mem E x then lam E else 0) = 1 := by
        rw [sum_eq_single (∅ : Finset α)]
        · simp [hmem0, hlam]
        · intro E _ hE; simp [hx E ‹_› hE]
        · intro h; exact absurd h0 h
      rw [this]; norm_num
    · positivity
  calc ((A.filter (fun x => ∀ E ∈ D, E ≠ ∅ → ¬ mem E x)).card : ℝ)
      = ∑ x ∈ A, if ∀ E ∈ D, E ≠ ∅ → ¬ mem E x then (1 : ℝ) else 0 := by
        rw [card_filter]; push_cast; rfl
    _ ≤ ∑ x ∈ A, (∑ E ∈ D, if mem E x then lam E else 0) ^ 2 := sum_le_sum hpt
    _ = ∑ E ∈ D, ∑ F ∈ D, lam E * lam F * ((A.filter (mem (E ∪ F))).card : ℝ) := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun E _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun F _ => ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        by_cases hE : mem E x <;> by_cases hF : mem F x <;> simp [hE, hF, hmem]

/-- The Selberg upper bound with a relative error `δ` in the counts of the test sets. -/
theorem selberg_upper_bound (hq : ∀ P, 1 < q P) {D : Finset (Finset α)} (hD : DownClosed D)
    (h0 : ∅ ∈ D) {β : Type*} (A : Finset β) (mem : Finset α → β → Prop)
    [∀ E x, Decidable (mem E x)] (hmem : ∀ E F x, mem (E ∪ F) x ↔ mem E x ∧ mem F x)
    (hmem0 : ∀ x, mem ∅ x) {W δ : ℝ}
    (hA : ∀ E ∈ D, ∀ F ∈ D, |((A.filter (mem (E ∪ F))).card : ℝ) - W / normS q (E ∪ F)| ≤
      δ * W / normS q (E ∪ F)) :
    ((A.filter (fun x => ∀ E ∈ D, E ≠ ∅ → ¬ mem E x)).card : ℝ) ≤
      W / bigG q D + δ * W * ∑ E ∈ D, ∑ F ∈ D, normS q E * normS q F / normS q (E ∪ F) := by
  set lam := selbergLambda q D
  refine (selberg_sieve_count A mem hmem hmem0 h0 lam (selbergLambda_empty hq h0)).trans ?_
  have hmain := selbergLambda_main_form hq hD h0
  have split : ∀ E ∈ D, ∀ F ∈ D, lam E * lam F * ((A.filter (mem (E ∪ F))).card : ℝ) ≤
      W * (lam E * lam F / normS q (E ∪ F)) +
        δ * W * (normS q E * normS q F / normS q (E ∪ F)) := by
    intro E hE F hF
    have hN := normS_pos hq (E ∪ F)
    have h1 := selbergLambda_abs_le hq h0 E
    have h2 := selbergLambda_abs_le hq h0 F
    set c := ((A.filter (mem (E ∪ F))).card : ℝ)
    have hc : lam E * lam F * c = W * (lam E * lam F / normS q (E ∪ F)) +
        lam E * lam F * (c - W / normS q (E ∪ F)) := by ring
    rw [hc]
    have hprod : |lam E * lam F| ≤ normS q E * normS q F := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (normS_pos hq E).le
    have herr : lam E * lam F * (c - W / normS q (E ∪ F)) ≤
        (normS q E * normS q F) * (δ * W / normS q (E ∪ F)) := by
      calc lam E * lam F * (c - W / normS q (E ∪ F))
          ≤ |lam E * lam F * (c - W / normS q (E ∪ F))| := le_abs_self _
        _ = |lam E * lam F| * |c - W / normS q (E ∪ F)| := abs_mul _ _
        _ ≤ (normS q E * normS q F) * (δ * W / normS q (E ∪ F)) :=
            mul_le_mul hprod (hA E hE F hF) (abs_nonneg _)
              (mul_pos (normS_pos hq E) (normS_pos hq F)).le
    have : (normS q E * normS q F) * (δ * W / normS q (E ∪ F)) =
        δ * W * (normS q E * normS q F / normS q (E ∪ F)) := by ring
    linarith
  calc ∑ E ∈ D, ∑ F ∈ D, lam E * lam F * ((A.filter (mem (E ∪ F))).card : ℝ)
      ≤ ∑ E ∈ D, ∑ F ∈ D, (W * (lam E * lam F / normS q (E ∪ F)) +
          δ * W * (normS q E * normS q F / normS q (E ∪ F))) :=
        sum_le_sum fun E hE => sum_le_sum fun F hF => split E hE F hF
    _ = W / bigG q D + δ * W * ∑ E ∈ D, ∑ F ∈ D, normS q E * normS q F / normS q (E ∪ F) := by
        simp_rw [sum_add_distrib, ← mul_sum]
        rw [hmain]; ring

/-- The reciprocal norm sum over the ideals with radical `E` (geometric series). -/
theorem geom_tail_le {r : ℝ} (hr : 1 < r) (M : ℕ) :
    ∑ e ∈ Finset.Icc 1 M, (1 / r) ^ e ≤ 1 / (r - 1) := by
  have hx0 : 0 < 1 / r := by positivity
  have hx1 : 1 / r < 1 := by rw [div_lt_one (by linarith)]; exact hr
  have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
    intro e he; simp only [Finset.mem_Icc] at he; simp only [Finset.mem_range]; omega
  have h1 : ∑ e ∈ Finset.Icc 1 M, (1 / r) ^ e = ∑ e ∈ Finset.range (M + 1), (1 / r) ^ e - 1 := by
    rw [← Finset.sum_sdiff hsub]
    have : Finset.range (M + 1) \ Finset.Icc 1 M = {0} := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_singleton]; omega
    rw [this]; simp
  rw [h1, geom_sum_eq hx1.ne]
  have hpow : 0 ≤ (1 / r) ^ (M + 1) := by positivity
  have hr1 : 0 < r - 1 := by linarith
  rw [div_sub_one (by linarith), le_div_iff₀ hr1]
  have e1 : (1 / r) ^ (M + 1) - 1 - (1 / r - 1) = (1 / r) ^ (M + 1) - 1 / r := by ring
  rw [e1, div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
  have : 1 / r * r = 1 := by field_simp
  nlinarith

/-- The harmonic lower bound `G ≥ ∑_{N I ≤ z} 1 / N I`: here `𝒟` is the set of squarefree
ideals of norm at most `z` over a finite set of prime ideals, and an ideal is an exponent vector
`f`, of norm `∏ q P ^ f P`. -/
theorem harmonic_le_bigG [Fintype α] (hq : ∀ P, 1 < q P) (z : ℝ) (T : Finset (α → ℕ))
    (hT : ∀ f ∈ T, ∏ P, q P ^ f P ≤ z) :
    ∑ f ∈ T, 1 / ∏ P, q P ^ f P ≤
      bigG q ((Finset.univ : Finset α).powerset.filter (fun E => normS q E ≤ z)) := by
  classical
  set D := (Finset.univ : Finset α).powerset.filter (fun E => normS q E ≤ z)
  set supp : (α → ℕ) → Finset α := fun f => Finset.univ.filter (fun P => f P ≠ 0)
  -- every support lies in `D`
  have hsuppD : ∀ f ∈ T, supp f ∈ D := by
    intro f hf
    simp only [D, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine le_trans ?_ (hT f hf)
    unfold normS
    rw [← Finset.prod_subset (Finset.subset_univ (supp f))]
    · refine Finset.prod_le_prod₀ (fun P _ => by linarith [hq P]) fun P hP => ?_
      have : f P ≠ 0 := by simpa [supp] using hP
      calc q P = q P ^ 1 := (pow_one _).symm
        _ ≤ q P ^ f P := pow_le_pow_right₀ (hq P).le (Nat.one_le_iff_ne_zero.mpr this)
    · intro P _ hP
      have : f P = 0 := by simpa [supp] using hP
      simp [this]
  rw [← Finset.sum_fiberwise_of_maps_to hsuppD]
  unfold bigG
  refine Finset.sum_le_sum fun E _ => ?_
  -- bound the fibre over the support `E`
  set M := T.sup (fun f => Finset.univ.sup f)
  have hfM : ∀ f ∈ T, ∀ P, f P ≤ M := fun f hf P =>
    (Finset.le_sup (f := f) (Finset.mem_univ P)).trans (Finset.le_sup (f := fun f =>
      Finset.univ.sup f) hf)
  set S : α → Finset ℕ := fun P => if P ∈ E then Finset.Icc 1 M else {0}
  have hsub : T.filter (fun f => supp f = E) ⊆ Fintype.piFinset S := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Fintype.mem_piFinset]
    intro P
    by_cases hP : P ∈ E
    · simp only [S, hP, ↓reduceIte, Finset.mem_Icc]
      refine ⟨?_, hfM f hf.1 P⟩
      rw [← hf.2] at hP
      have : f P ≠ 0 := by simpa [supp] using hP
      omega
    · simp only [S, hP, ↓reduceIte, Finset.mem_singleton]
      rw [← hf.2] at hP
      simpa [supp] using hP
  have hterm : ∀ f : α → ℕ, 1 / ∏ P, q P ^ f P = ∏ P, (1 / q P) ^ f P := by
    intro f; rw [one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun P _ => by rw [one_div, inv_pow]
  calc ∑ f ∈ T with supp f = E, 1 / ∏ P, q P ^ f P
      ≤ ∑ f ∈ Fintype.piFinset S, 1 / ∏ P, q P ^ f P :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => by
          have : 0 < ∏ P, q P ^ f P := Finset.prod_pos fun P _ => by
            have := hq P; positivity
          positivity
    _ = ∏ P, ∑ e ∈ S P, (1 / q P) ^ e := by
        simp_rw [hterm]
        rw [Finset.prod_univ_sum]
    _ = ∏ P ∈ E, ∑ e ∈ Finset.Icc 1 M, (1 / q P) ^ e := by
        rw [← Finset.prod_subset (Finset.subset_univ E)]
        · exact Finset.prod_congr rfl fun P hP => by simp [S, hP]
        · intro P _ hP; simp [S, hP]
    _ ≤ ∏ P ∈ E, 1 / (q P - 1) :=
        Finset.prod_le_prod₀ (fun P _ => Finset.sum_nonneg fun e _ => by
          have := hq P; positivity) fun P _ => geom_tail_le (hq P) M
    _ = 1 / gS q E := by unfold gS; rw [Finset.prod_div_distrib, Finset.prod_const_one]

end Erdos951Shapiro

end
