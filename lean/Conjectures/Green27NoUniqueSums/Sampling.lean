import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Counting colors in a sample: the estimates (3), (4) and (5) of Section 3

A bipartite multigraph has a finite edge set `E`, endpoints `ex e ∈ X`, `ey e ∈ Y` and colors
`col e ∈ Γ`.  The two vertex sets are sampled independently, every vertex of `X` with probability
`P` and every vertex of `Y` with probability `Q` (when `X` and `Y` are two copies of the same
objects, the copies are still tested independently, as in the written proof).  A sample is a pair
of functions `ω : X → Bool`, `τ : Y → Bool`, with probability weight
`∏ x, (P or 1 - P) * ∏ y, (Q or 1 - Q)`.  The count `cntY` counts sampled edges (both endpoints
selected) with multiplicity and `cntC c` those of color `c`; `M = P Q |E|`.

* `expect_cntY`: `𝔼 cntY = M`.
* `variance_bound` (3): `𝔼 cntY ^ 2 - M ^ 2 ≤ M (d + Q D₁ + P D₂)`, i.e.
  `Var Y / M ^ 2 ≤ d / M + D₁ / (P e) + D₂ / (Q e)` (`variance_ratio_bound`), where `D₁, D₂` bound
  the degrees and `d` the parallel multiplicity.
* `color_moment_bound` (4): `𝔼 ∑ c, cntC c ^ 2 ≤ M (d' + Q D₁' + P D₂' + P Q F)` with the same
  bounds inside one color and `F` bounding the number of edges of a color.
* `colors_reached` (5): if the right side of (3) is at most `1 / 16`, then with probability at
  least `1 / 2` at least `M / (16 (d' + Q D₁' + P D₂' + P Q F))` colors are reached.
-/

open Finset

namespace Green27NoUniqueSums

section Sampling

variable {X Y E Γ : Type*} [Fintype X] [Fintype Y] [Fintype E] [Fintype Γ]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Γ]

/-- The indicator of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by unfold ind; split_ifs <;> norm_num

theorem ind_mul_self (b : Bool) : ind b * ind b = ind b := by unfold ind; split_ifs <;> norm_num

omit [DecidableEq X] in
/-- The probability weight of a sample of `X` with rate `P`. -/
def wt (P : ℝ) (ω : X → Bool) : ℝ := ∏ x, if ω x then P else 1 - P

omit [DecidableEq X] in
theorem wt_nonneg {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (ω : X → Bool) : 0 ≤ wt P ω :=
  prod_nonneg fun x _ => by split_ifs <;> linarith

/-- `𝔼 ∏_{x ∈ A} [x selected] = P ^ |A|`. -/
theorem sum_wt_prod_ind (P : ℝ) (A : Finset X) :
    ∑ ω : X → Bool, wt P ω * ∏ x ∈ A, ind (ω x) = P ^ A.card := by
  have h1 : ∀ ω : X → Bool, wt P ω * ∏ x ∈ A, ind (ω x) =
      ∏ x, ((if ω x then P else 1 - P) * (if x ∈ A then ind (ω x) else 1)) := by
    intro ω
    rw [prod_mul_distrib, wt]
    congr 1
    rw [prod_ite_mem, univ_inter]
  simp_rw [h1]
  have h2 := prod_univ_sum (fun _ : X => (univ : Finset Bool))
    (fun x b => (if b then P else 1 - P) * (if x ∈ A then ind b else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ x, ∑ b ∈ (univ : Finset Bool),
      (if b then P else 1 - P) * (if x ∈ A then ind b else 1) = if x ∈ A then P else 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [ind, hx]
  simp_rw [h3]
  rw [prod_ite_mem univ A (fun _ => P), univ_inter, prod_const]

theorem sum_wt (P : ℝ) : ∑ ω : X → Bool, wt P ω = 1 := by
  have := sum_wt_prod_ind (X := X) P ∅
  simpa using this

theorem sum_wt_ind_pair (P : ℝ) (x x' : X) :
    ∑ ω : X → Bool, wt P ω * (ind (ω x) * ind (ω x')) = P ^ (if x = x' then 1 else 2) := by
  by_cases h : x = x'
  · subst h
    have := sum_wt_prod_ind P {x}
    simp only [prod_singleton, card_singleton] at this
    simp only [ind_mul_self, ite_true]
    exact this
  · have h2 : ∑ ω : X → Bool, wt P ω * (ind (ω x) * ind (ω x')) = P ^ 2 := by
      simpa [prod_pair h, card_pair h] using sum_wt_prod_ind P {x, x'}
    simp only [h, ite_false]
    exact h2

theorem sum_wt_ind (P : ℝ) (x : X) : ∑ ω : X → Bool, wt P ω * ind (ω x) = P := by
  have := sum_wt_prod_ind P {x}
  simpa using this

/-- Expectation over two independent samples. -/
def expect (P Q : ℝ) (F : (X → Bool) → (Y → Bool) → ℝ) : ℝ :=
  ∑ ω : X → Bool, ∑ τ : Y → Bool, wt P ω * wt Q τ * F ω τ

theorem expect_add (P Q : ℝ) (F G : (X → Bool) → (Y → Bool) → ℝ) :
    expect P Q (fun ω τ => F ω τ + G ω τ) = expect P Q F + expect P Q G := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_smul (P Q : ℝ) (a : ℝ) (F : (X → Bool) → (Y → Bool) → ℝ) :
    expect P Q (fun ω τ => a * F ω τ) = a * expect P Q F := by
  simp only [expect, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem expect_sum {ι : Type*} (s : Finset ι) (P Q : ℝ)
    (F : ι → (X → Bool) → (Y → Bool) → ℝ) :
    expect P Q (fun ω τ => ∑ i ∈ s, F i ω τ) = ∑ i ∈ s, expect P Q (F i) := by
  simp only [expect, mul_sum]
  calc _ = ∑ ω : X → Bool, ∑ i ∈ s, ∑ τ : Y → Bool, wt P ω * wt Q τ * F i ω τ :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem expect_const (P Q a : ℝ) : expect (X := X) (Y := Y) P Q (fun _ _ => a) = a := by
  simp only [expect, mul_assoc, ← mul_sum, ← sum_mul, sum_wt, one_mul]

theorem expect_mono {P Q : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    {F G : (X → Bool) → (Y → Bool) → ℝ} (h : ∀ ω τ, F ω τ ≤ G ω τ) :
    expect P Q F ≤ expect P Q G :=
  sum_le_sum fun ω _ => sum_le_sum fun τ _ =>
    mul_le_mul_of_nonneg_left (h ω τ) (mul_nonneg (wt_nonneg hP0 hP1 ω) (wt_nonneg hQ0 hQ1 τ))

theorem expect_sep (P Q : ℝ) (f : (X → Bool) → ℝ) (g : (Y → Bool) → ℝ) :
    expect P Q (fun ω τ => f ω * g τ) =
      (∑ ω : X → Bool, wt P ω * f ω) * ∑ τ : Y → Bool, wt Q τ * g τ := by
  simp only [expect, sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (ex : E → X) (ey : E → Y) (col : E → Γ)

/-- Edge `e` is sampled (as a `0/1` real). -/
def sampled (e : E) (ω : X → Bool) (τ : Y → Bool) : ℝ := ind (ω (ex e)) * ind (τ (ey e))

/-- The number of sampled edges, with multiplicity. -/
def cntY (ω : X → Bool) (τ : Y → Bool) : ℝ := ∑ e, sampled ex ey e ω τ

/-- The number of sampled edges of color `c`. -/
def cntC (c : Γ) (ω : X → Bool) (τ : Y → Bool) : ℝ :=
  ∑ e ∈ univ.filter (fun e => col e = c), sampled ex ey e ω τ

/-- The second moment of a pair of edges. -/
def pairVal (P Q : ℝ) (e e' : E) : ℝ :=
  P ^ (if ex e = ex e' then 1 else 2) * Q ^ (if ey e = ey e' then 1 else 2)

omit [Fintype E] in
theorem expect_sampled (P Q : ℝ) (e : E) : expect P Q (sampled ex ey e) = P * Q := by
  unfold sampled
  rw [expect_sep, sum_wt_ind, sum_wt_ind]

omit [Fintype E] in
theorem expect_sampled_pair (P Q : ℝ) (e e' : E) :
    expect P Q (fun ω τ => sampled ex ey e ω τ * sampled ex ey e' ω τ) = pairVal ex ey P Q e e' := by
  have : (fun ω τ => sampled ex ey e ω τ * sampled ex ey e' ω τ) =
      fun ω τ => (ind (ω (ex e)) * ind (ω (ex e'))) * (ind (τ (ey e)) * ind (τ (ey e'))) := by
    funext ω τ; unfold sampled; ring
  rw [this, expect_sep, sum_wt_ind_pair, sum_wt_ind_pair]
  rfl

/-- `𝔼 Y = M = P Q |E|`. -/
theorem expect_cntY (P Q : ℝ) :
    expect P Q (cntY ex ey) = P * Q * Fintype.card E := by
  unfold cntY
  rw [expect_sum, sum_congr rfl fun e _ => expect_sampled ex ey P Q e, sum_const, card_univ,
    nsmul_eq_mul]
  ring

theorem expect_cntY_sq (P Q : ℝ) :
    expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) = ∑ e, ∑ e', pairVal ex ey P Q e e' := by
  have : (fun ω τ => cntY ex ey ω τ ^ 2) =
      fun ω τ => ∑ e, ∑ e', sampled ex ey e ω τ * sampled ex ey e' ω τ := by
    funext ω τ; unfold cntY; rw [sq, sum_mul_sum]
  rw [this, expect_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [expect_sum]
  exact sum_congr rfl fun e' _ => expect_sampled_pair ex ey P Q e e'

theorem expect_color_sq (P Q : ℝ) :
    expect P Q (fun ω τ => ∑ c, cntC ex ey col c ω τ ^ 2) =
      ∑ e, ∑ e' ∈ univ.filter (fun e' => col e' = col e), pairVal ex ey P Q e e' := by
  have : (fun ω τ => ∑ c, cntC ex ey col c ω τ ^ 2) =
      fun ω τ => ∑ e, ∑ e' ∈ univ.filter (fun e' => col e' = col e),
        sampled ex ey e ω τ * sampled ex ey e' ω τ := by
    funext ω τ
    unfold cntC
    simp_rw [sq, sum_mul_sum]
    rw [← sum_fiberwise univ col (fun e => ∑ e' ∈ univ.filter (fun e' => col e' = col e),
      sampled ex ey e ω τ * sampled ex ey e' ω τ)]
    refine sum_congr rfl fun c _ => sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2]
  rw [this, expect_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [expect_sum]
  exact sum_congr rfl fun e' _ => expect_sampled_pair ex ey P Q e e'

omit [Fintype E] in
/-- Counting edges `e'` with an indicator. -/
theorem sum_ite_le_card {p : E → Prop} [DecidablePred p] {s : Finset E} (a b : ℝ) (ha : 0 ≤ a)
    (h : (s.filter p).card ≤ b) :
    ∑ e' ∈ s, (if p e' then a else 0) ≤ b * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h ha

/-- **Estimate (3).**  `Var Y ≤ M (d + Q D₁ + P D₂)`, with `D₁, D₂` bounding the degrees on the two
sides and `d` the parallel multiplicity. -/
theorem variance_bound {P Q : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (D₁ D₂ d : ℝ) (hD₁ : ∀ x, ((univ.filter (fun e => ex e = x)).card : ℝ) ≤ D₁)
    (hD₂ : ∀ y, ((univ.filter (fun e => ey e = y)).card : ℝ) ≤ D₂)
    (hd : ∀ x y, ((univ.filter (fun e => ex e = x ∧ ey e = y)).card : ℝ) ≤ d) :
    expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) - (P * Q * Fintype.card E) ^ 2 ≤
      P * Q * Fintype.card E * (d + Q * D₁ + P * D₂) := by
  rw [expect_cntY_sq]
  have hM : (P * Q * Fintype.card E) ^ 2 = ∑ _e : E, ∑ _e' : E, P ^ 2 * Q ^ 2 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [hM, ← sum_sub_distrib]
  have hPQ : 0 ≤ P * Q := mul_nonneg hP0 hQ0
  have key : ∀ e e' : E, pairVal ex ey P Q e e' - P ^ 2 * Q ^ 2 ≤
      (if ex e' = ex e ∧ ey e' = ey e then P * Q else 0) +
      (if ex e' = ex e then P * Q ^ 2 else 0) + (if ey e' = ey e then P ^ 2 * Q else 0) := by
    intro e e'
    unfold pairVal
    have h1 : 0 ≤ P * Q ^ 2 := by positivity
    have h2 : 0 ≤ P ^ 2 * Q := by positivity
    have h3 : 0 ≤ P ^ 2 * Q ^ 2 := by positivity
    by_cases hx : ex e = ex e' <;> by_cases hy : ey e = ey e' <;>
      simp only [hx, hy, eq_comm (a := ex e'), eq_comm (a := ey e'), ite_true, ite_false,
        and_self, and_true, and_false] <;> nlinarith
  calc ∑ e, (∑ e', pairVal ex ey P Q e e' - ∑ _e' : E, P ^ 2 * Q ^ 2)
      = ∑ e, ∑ e', (pairVal ex ey P Q e e' - P ^ 2 * Q ^ 2) := by
        simp only [sum_sub_distrib]
    _ ≤ ∑ e : E, (d * (P * Q) + D₁ * (P * Q ^ 2) + D₂ * (P ^ 2 * Q)) := by
        refine sum_le_sum fun e _ => ?_
        refine le_trans (sum_le_sum fun e' _ => key e e') ?_
        rw [sum_add_distrib, sum_add_distrib]
        have a1 := sum_ite_le_card (s := univ) (p := fun e' => ex e' = ex e ∧ ey e' = ey e)
          (P * Q) d hPQ (hd _ _)
        have a2 := sum_ite_le_card (s := univ) (p := fun e' => ex e' = ex e)
          (P * Q ^ 2) D₁ (by positivity) (hD₁ _)
        have a3 := sum_ite_le_card (s := univ) (p := fun e' => ey e' = ey e)
          (P ^ 2 * Q) D₂ (by positivity) (hD₂ _)
        linarith
    _ = P * Q * Fintype.card E * (d + Q * D₁ + P * D₂) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **Estimate (3), ratio form.**  `Var Y / M ^ 2 ≤ d / M + D₁ / (P e) + D₂ / (Q e)`. -/
theorem variance_ratio_bound {P Q : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q)
    (hE : 0 < Fintype.card E)
    (D₁ D₂ d : ℝ) (hD₁ : ∀ x, ((univ.filter (fun e => ex e = x)).card : ℝ) ≤ D₁)
    (hD₂ : ∀ y, ((univ.filter (fun e => ey e = y)).card : ℝ) ≤ D₂)
    (hd : ∀ x y, ((univ.filter (fun e => ex e = x ∧ ey e = y)).card : ℝ) ≤ d) :
    (expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) - (P * Q * Fintype.card E) ^ 2) /
        (P * Q * Fintype.card E) ^ 2 ≤
      d / (P * Q * Fintype.card E) + D₁ / (P * Fintype.card E) + D₂ / (Q * Fintype.card E) := by
  have he : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have hM : 0 < P * Q * Fintype.card E := by positivity
  have h := variance_bound ex ey hP0.le hQ0.le D₁ D₂ d hD₁ hD₂ hd
  rw [div_le_iff₀ (by positivity)]
  have : (d / (P * Q * Fintype.card E) + D₁ / (P * Fintype.card E) +
      D₂ / (Q * Fintype.card E)) * (P * Q * Fintype.card E) ^ 2 =
      P * Q * Fintype.card E * (d + Q * D₁ + P * D₂) := by
    field_simp
  rw [this]; exact h

/-- **Estimate (4).**  `𝔼 ∑_c Y_c ^ 2 ≤ M (d' + Q D₁' + P D₂' + P Q F)`, where `D₁', D₂', d'` are
the degree and multiplicity bounds within one color and `F` bounds the edges of one color. -/
theorem color_moment_bound {P Q : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (D₁' D₂' d' F : ℝ)
    (hD₁ : ∀ x c, ((univ.filter (fun e => ex e = x ∧ col e = c)).card : ℝ) ≤ D₁')
    (hD₂ : ∀ y c, ((univ.filter (fun e => ey e = y ∧ col e = c)).card : ℝ) ≤ D₂')
    (hd : ∀ x y c, ((univ.filter (fun e => ex e = x ∧ ey e = y ∧ col e = c)).card : ℝ) ≤ d')
    (hF : ∀ c, ((univ.filter (fun e => col e = c)).card : ℝ) ≤ F) :
    expect P Q (fun ω τ => ∑ c, cntC ex ey col c ω τ ^ 2) ≤
      P * Q * Fintype.card E * (d' + Q * D₁' + P * D₂' + P * Q * F) := by
  rw [expect_color_sq]
  have hPQ : 0 ≤ P * Q := mul_nonneg hP0 hQ0
  have key : ∀ e e' : E, (if col e' = col e then pairVal ex ey P Q e e' else 0) ≤
      (if ex e' = ex e ∧ ey e' = ey e ∧ col e' = col e then P * Q else 0) +
      (if ex e' = ex e ∧ col e' = col e then P * Q ^ 2 else 0) +
      (if ey e' = ey e ∧ col e' = col e then P ^ 2 * Q else 0) +
      (if col e' = col e then P ^ 2 * Q ^ 2 else 0) := by
    intro e e'
    unfold pairVal
    have h1 : 0 ≤ P * Q ^ 2 := by positivity
    have h2 : 0 ≤ P ^ 2 * Q := by positivity
    have h3 : 0 ≤ P ^ 2 * Q ^ 2 := by positivity
    by_cases hc : col e' = col e
    · by_cases hx : ex e = ex e' <;> by_cases hy : ey e = ey e' <;>
        simp only [hc, hx, hy, eq_comm (a := ex e'), eq_comm (a := ey e'), ite_true, ite_false,
          and_self, and_true, and_false] <;> nlinarith
    · simp only [hc, ite_false, and_false, add_zero, le_refl]
  calc ∑ e, ∑ e' ∈ univ.filter (fun e' => col e' = col e), pairVal ex ey P Q e e'
      = ∑ e, ∑ e', (if col e' = col e then pairVal ex ey P Q e e' else 0) := by
        simp only [sum_filter]
    _ ≤ ∑ e : E, (d' * (P * Q) + D₁' * (P * Q ^ 2) + D₂' * (P ^ 2 * Q) + F * (P ^ 2 * Q ^ 2)) := by
        refine sum_le_sum fun e _ => ?_
        refine le_trans (sum_le_sum fun e' _ => key e e') ?_
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
        have a1 := sum_ite_le_card (s := univ)
          (p := fun e' => ex e' = ex e ∧ ey e' = ey e ∧ col e' = col e) (P * Q) d' hPQ (hd _ _ _)
        have a2 := sum_ite_le_card (s := univ) (p := fun e' => ex e' = ex e ∧ col e' = col e)
          (P * Q ^ 2) D₁' (by positivity) (hD₁ _ _)
        have a3 := sum_ite_le_card (s := univ) (p := fun e' => ey e' = ey e ∧ col e' = col e)
          (P ^ 2 * Q) D₂' (by positivity) (hD₂ _ _)
        have a4 := sum_ite_le_card (s := univ) (p := fun e' => col e' = col e)
          (P ^ 2 * Q ^ 2) F (by positivity) (hF _)
        linarith
    _ = P * Q * Fintype.card E * (d' + Q * D₁' + P * D₂' + P * Q * F) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The number of colors reached by a sample. -/
noncomputable def colorsReached (ω : X → Bool) (τ : Y → Bool) : ℕ :=
  (univ.filter (fun c => 0 < cntC ex ey col c ω τ)).card

/-- The probability of an event. -/
def prob (P Q : ℝ) (B : (X → Bool) → (Y → Bool) → Prop) [∀ ω τ, Decidable (B ω τ)] : ℝ :=
  expect P Q (fun ω τ => if B ω τ then 1 else 0)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem cntY_eq_sum_cntC (ω : X → Bool) (τ : Y → Bool) :
    cntY ex ey ω τ = ∑ c, cntC ex ey col c ω τ := by
  unfold cntY cntC
  rw [sum_fiberwise]

omit [Fintype X] [Fintype Y] [Fintype Γ] [DecidableEq X] [DecidableEq Y] in
theorem cntC_nonneg (c : Γ) (ω : X → Bool) (τ : Y → Bool) : 0 ≤ cntC ex ey col c ω τ :=
  sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- Cauchy–Schwarz: `Y ^ 2 ≤ (colors reached) * ∑_c Y_c ^ 2`. -/
theorem cntY_sq_le (ω : X → Bool) (τ : Y → Bool) :
    cntY ex ey ω τ ^ 2 ≤ colorsReached ex ey col ω τ * ∑ c, cntC ex ey col c ω τ ^ 2 := by
  rw [cntY_eq_sum_cntC ex ey col]
  set S := univ.filter (fun c => 0 < cntC ex ey col c ω τ)
  have h0 : ∀ c ∉ S, cntC ex ey col c ω τ = 0 := by
    intro c hc
    simp only [S, mem_filter, mem_univ, true_and, not_lt] at hc
    exact le_antisymm hc (cntC_nonneg ex ey col c ω τ)
  have hsum : ∑ c, cntC ex ey col c ω τ = ∑ c ∈ S, cntC ex ey col c ω τ :=
    (sum_subset (subset_univ S) fun c _ hc => h0 c hc).symm
  have hsq : ∑ c ∈ S, cntC ex ey col c ω τ ^ 2 ≤ ∑ c, cntC ex ey col c ω τ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
  rw [hsum]
  calc (∑ c ∈ S, cntC ex ey col c ω τ) ^ 2 ≤ S.card * ∑ c ∈ S, cntC ex ey col c ω τ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * ∑ c, cntC ex ey col c ω τ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    _ = colorsReached ex ey col ω τ * ∑ c, cntC ex ey col c ω τ ^ 2 := rfl

/-- **Estimate (5).**  Suppose the right side of (3) is at most `1 / 16`.  Then with probability at
least `1 / 2` the number of colors reached is at least
`M / (16 (d' + Q D₁' + P D₂' + P Q F))`. -/
theorem colors_reached {P Q : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1)
    (hE : 0 < Fintype.card E)
    (D₁ D₂ d : ℝ) (hD₁ : ∀ x, ((univ.filter (fun e => ex e = x)).card : ℝ) ≤ D₁)
    (hD₂ : ∀ y, ((univ.filter (fun e => ey e = y)).card : ℝ) ≤ D₂)
    (hd : ∀ x y, ((univ.filter (fun e => ex e = x ∧ ey e = y)).card : ℝ) ≤ d)
    (D₁' D₂' d' F : ℝ)
    (hD₁' : ∀ x c, ((univ.filter (fun e => ex e = x ∧ col e = c)).card : ℝ) ≤ D₁')
    (hD₂' : ∀ y c, ((univ.filter (fun e => ey e = y ∧ col e = c)).card : ℝ) ≤ D₂')
    (hd' : ∀ x y c, ((univ.filter (fun e => ex e = x ∧ ey e = y ∧ col e = c)).card : ℝ) ≤ d')
    (hF : ∀ c, ((univ.filter (fun e => col e = c)).card : ℝ) ≤ F)
    (h3 : d / (P * Q * Fintype.card E) + D₁ / (P * Fintype.card E) +
      D₂ / (Q * Fintype.card E) ≤ 1 / 16) :
    1 / 2 ≤ prob P Q (fun ω τ => P * Q * Fintype.card E /
      (16 * (d' + Q * D₁' + P * D₂' + P * Q * F)) ≤ colorsReached ex ey col ω τ) := by
  classical
  set M := P * Q * Fintype.card E with hM
  set X0 := d' + Q * D₁' + P * D₂' + P * Q * F with hX0
  have he : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have hMpos : 0 < M := by positivity
  -- `d' ≥ 1`, so `X0 > 0`
  obtain ⟨e0⟩ : Nonempty E := Fintype.card_pos_iff.1 hE
  have hd'1 : 1 ≤ d' := by
    have := hd' (ex e0) (ey e0) (col e0)
    have h1 : 1 ≤ ((univ.filter (fun e => ex e = ex e0 ∧ ey e = ey e0 ∧ col e = col e0)).card
      : ℝ) := by
      exact_mod_cast card_pos.2 ⟨e0, by simp⟩
    linarith
  have hD1' : 0 ≤ D₁' := le_trans (Nat.cast_nonneg _) (hD₁' (ex e0) (col e0))
  have hD2' : 0 ≤ D₂' := le_trans (Nat.cast_nonneg _) (hD₂' (ey e0) (col e0))
  have hF0 : 0 ≤ F := le_trans (Nat.cast_nonneg _) (hF (col e0))
  have hX0pos : 0 < X0 := by
    have : 0 ≤ Q * D₁' + P * D₂' + P * Q * F := by positivity
    linarith
  -- the variance bound and the color moment bound
  have hvar := variance_bound ex ey hP0.le hQ0.le D₁ D₂ d hD₁ hD₂ hd
  have hvar' : expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) - M ^ 2 ≤ M ^ 2 / 16 := by
    have h := variance_ratio_bound ex ey hP0 hQ0 hE D₁ D₂ d hD₁ hD₂ hd
    rw [div_le_iff₀ (by positivity)] at h
    nlinarith
  have hmom := color_moment_bound ex ey col hP0.le hQ0.le D₁' D₂' d' F hD₁' hD₂' hd' hF
  rw [← hX0] at hmom
  have hEY : expect P Q (cntY ex ey) = M := expect_cntY ex ey P Q
  -- the pointwise inequality
  have hpt : ∀ ω τ, 1 - (cntY ex ey ω τ - M) ^ 2 / (M / 2) ^ 2 -
      (∑ c, cntC ex ey col c ω τ ^ 2) / (4 * (M * X0)) ≤
      (if M / (16 * X0) ≤ colorsReached ex ey col ω τ then 1 else 0) := by
    intro ω τ
    set Yv := cntY ex ey ω τ
    set Z := ∑ c, cntC ex ey col c ω τ ^ 2
    have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
    have hA : 0 ≤ (Yv - M) ^ 2 / (M / 2) ^ 2 := by positivity
    have hB : 0 ≤ Z / (4 * (M * X0)) := by positivity
    split_ifs with hgood
    · linarith
    · -- either `Y < M / 2` or `Z > 4 M X0`
      by_cases hY : M / 2 ≤ Yv
      · by_cases hZ : Z ≤ 4 * (M * X0)
        · exfalso
          apply hgood
          have hCS : Yv ^ 2 ≤ colorsReached ex ey col ω τ * Z := cntY_sq_le ex ey col ω τ
          have hYpos : 0 < Yv := by linarith
          have hZpos : 0 < Z := by
            by_contra hz
            push Not at hz
            have : Z = 0 := le_antisymm hz hZ0
            rw [this, mul_zero] at hCS
            nlinarith
          rw [div_le_iff₀ (by positivity)]
          -- `(M/2)^2 ≤ Y^2 ≤ k Z ≤ k * 4 M X0`
          have h1 : (M / 2) ^ 2 ≤ Yv ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
          have h2 : (colorsReached ex ey col ω τ : ℝ) * Z ≤
              colorsReached ex ey col ω τ * (4 * (M * X0)) :=
            mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)
          nlinarith
        · push Not at hZ
          have : 1 ≤ Z / (4 * (M * X0)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
      · push Not at hY
        have : 1 ≤ (Yv - M) ^ 2 / (M / 2) ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
  have hmono := expect_mono (X := X) (Y := Y) hP0.le hP1 hQ0.le hQ1 (hpt)
  unfold prob
  refine le_trans ?_ hmono
  -- compute the expectation of the left side
  have hE1 : expect P Q (fun ω τ => 1 - (cntY ex ey ω τ - M) ^ 2 / (M / 2) ^ 2 -
      (∑ c, cntC ex ey col c ω τ ^ 2) / (4 * (M * X0))) =
      1 - (expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) - 2 * M * expect P Q (cntY ex ey) + M ^ 2)
        / (M / 2) ^ 2 -
      expect P Q (fun ω τ => ∑ c, cntC ex ey col c ω τ ^ 2) / (4 * (M * X0)) := by
    have : (fun ω τ => 1 - (cntY ex ey ω τ - M) ^ 2 / (M / 2) ^ 2 -
        (∑ c, cntC ex ey col c ω τ ^ 2) / (4 * (M * X0))) =
        fun ω τ => 1 + ((1 / (M / 2) ^ 2) * (- cntY ex ey ω τ ^ 2) +
          ((2 * M / (M / 2) ^ 2) * cntY ex ey ω τ + ((- M ^ 2 / (M / 2) ^ 2) +
          (- 1 / (4 * (M * X0))) * (∑ c, cntC ex ey col c ω τ ^ 2)))) := by
      funext ω τ; field_simp; ring
    rw [this, expect_add, expect_const, expect_add, expect_smul, expect_add, expect_smul,
      expect_add, expect_const, expect_smul]
    have hneg : expect P Q (fun ω τ => -cntY ex ey ω τ ^ 2) =
        -expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) := by
      have := expect_smul P Q (-1) (fun ω τ => cntY ex ey ω τ ^ 2)
      simp only [neg_one_mul] at this
      exact this
    rw [hneg]
    field_simp
    ring
  rw [hE1, hEY]
  have hfrac1 : (expect P Q (fun ω τ => cntY ex ey ω τ ^ 2) - 2 * M * M + M ^ 2) / (M / 2) ^ 2
      ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hfrac2 : expect P Q (fun ω τ => ∑ c, cntC ex ey col c ω τ ^ 2) / (4 * (M * X0)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end Sampling

end Green27NoUniqueSums
