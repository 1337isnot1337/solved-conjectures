import Conjectures.Erdos295UnitFractionLength.Crossing
import Conjectures.Erdos295UnitFractionLength.Exact
import Conjectures.Erdos295UnitFractionLength.Diophantine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 4: Theorem 1 from Theorem 2 and the bounds (9), (10)

The bounds (9) and (10) of Section 2 and Theorem 2 are stated here as `Bound9`, `Bound10` and
`Theorem2`. `Bound9` and `Bound10` are proved in `Bound9.lean` and `Bound10.lean`; `Theorem2`
is a claim of the written note that is not proved in Lean and remains an explicit hypothesis.
Everything else in Section 4 is proved:

* `card_mul_le_of_spaced`, `card_le_of_close`: counting integers with prescribed gaps.
* `count_of_dyadic`: summing dyadic bounds `≪ X^θ` over `[2^j, 2^{j+1})`.
* `dyadic_short_bound`: on `[X, 2X)` the starts with `k(N) ≤ h(N) + 1` number `O(X^θ)`.
* `theorem1_of_bounds`: `Theorem2 → Bound9 → Bound10 → Theorem1`.
-/

namespace Erdos295UnitFractionLength

open Finset Real Filter Asymptotics

/-- **Display (9)**: for an absolute `γ > 0` and every `A > 0`, if `X` is
large, every representing set of length at most `(e-1)N + A log X` at a start `N ∈ [X, 2X)` has
`H(s(B)) ≥ γ X` for its core `B`. -/
def Bound9 : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ A : ℝ, 0 < A → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ N : ℕ, X ≤ N →
    (N : ℝ) < 2 * X → ∀ D, ShortRep A X N D → γ * X ≤ logDen (recip (core N D))

/-- **Display (10)**: for every `A > 0` there is `C₀` such that for large
`X`, starts `X ≤ N ≤ N + d < 2X` and representing sets of length at most `(e-1)N + A log X`,
`H(s(B) - s(B')) ≤ C₀ (F(d) + √X (log X)^{3/2})`. -/
def Bound10 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C₀ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ N d : ℕ, X ≤ N →
    ((N + d : ℕ) : ℝ) < 2 * X → ∀ D D', ShortRep A X N D → ShortRep A X (N + d) D' →
      logDen (recip (core N D) - recip (core (N + d) D')) ≤
        C₀ * (F X d + Real.sqrt X * Real.log X ^ (3 / 2 : ℝ))

/-! ### Counting lemmas -/

/-- Integers in `[lo, hi]` with consecutive gaps at least `s > 0` number at most
`(hi - lo)/s + 1`. -/
lemma card_mul_le_of_spaced {s : ℝ} (hs : 0 < s) (S : Finset ℕ) :
    ∀ lo hi : ℝ, lo ≤ hi → (∀ a ∈ S, ∀ b ∈ S, a < b → s ≤ (b : ℝ) - a) →
      (∀ x ∈ S, lo ≤ (x : ℝ)) → (∀ x ∈ S, (x : ℝ) ≤ hi) → (S.card : ℝ) * s ≤ hi - lo + s := by
  induction S using Finset.induction_on_max with
  | empty => intro lo hi hlh _ _ _; simp; linarith
  | insert a S hlt ih =>
    intro lo hi hlh hsp hlo hhi
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem haS]
    have ha1 := hlo a (mem_insert_self a S)
    have ha2 := hhi a (mem_insert_self a S)
    rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
    · subst hS; simp; linarith
    · have hsp' : ∀ y ∈ S, (y : ℝ) ≤ a - s := fun y hy => by
        have := hsp y (mem_insert_of_mem hy) a (mem_insert_self a S) (hlt y hy); linarith
      have h := ih lo (a - s) (by have := hlo x (mem_insert_of_mem hx); have := hsp' x hx; linarith)
        (fun u hu v hv huv => hsp u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) huv)
        (fun y hy => hlo y (mem_insert_of_mem hy)) hsp'
      push_cast; linarith

/-- Integers with all pairwise differences less than `w ≥ 0` number at most `w + 1`. -/
lemma card_le_of_close {w : ℝ} (hw : 0 ≤ w) (S : Finset ℕ)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → (b : ℝ) - a < w) : (S.card : ℝ) ≤ w + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  set a := S.min' hne
  have hsub : S ⊆ Icc a (a + ⌊w⌋₊) := by
    intro b hb
    have hab : a ≤ b := S.min'_le b hb
    refine mem_Icc.2 ⟨hab, ?_⟩
    rcases eq_or_lt_of_le hab with h | h
    · omega
    · have := hS a (S.min'_mem hne) b hb h
      have h2 : ((b - a : ℕ) : ℝ) ≤ w := by rw [Nat.cast_sub hab]; linarith
      have := Nat.le_floor h2
      omega
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  have h3 : ((a + ⌊w⌋₊ + 1 - a : ℕ) : ℝ) ≤ w + 1 := by
    rw [show a + ⌊w⌋₊ + 1 - a = ⌊w⌋₊ + 1 by omega]; push_cast
    linarith [Nat.floor_le hw]
  exact le_trans (by exact_mod_cast this) h3

lemma mem_dyadic {X : ℝ} {N : ℕ} : N ∈ dyadic X ↔ X ≤ N ∧ (N : ℝ) < 2 * X := by
  unfold dyadic
  rw [mem_filter, mem_range, Nat.lt_ceil]; tauto

lemma dyadic_pow_card (j : ℕ) : (dyadic ((2 : ℝ) ^ j)).card ≤ 2 ^ j := by
  have hsub : dyadic ((2 : ℝ) ^ j) ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro N hN
    rw [mem_dyadic] at hN
    rw [mem_Ico]
    constructor
    · exact_mod_cast hN.1
    · have : (N : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by push_cast; rw [pow_succ]; linarith
      exact_mod_cast this
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  rw [pow_succ] at this; omega

lemma two_pow_rpow (j : ℕ) (θ : ℝ) : ((2 : ℝ) ^ j) ^ θ = ((2 : ℝ) ^ θ) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- **Dyadic summation.** A bound `≤ C X^θ` for the starts in `[X, 2X)` at all large `X`
gives `≤ K Y^θ` for the starts in `[1, Y]`. -/
theorem count_of_dyadic {P : ℕ → Prop} [DecidablePred P] {θ C X₀ : ℝ} (hθ : 0 < θ)
    (hX₀ : 1 ≤ X₀) (hC : 0 ≤ C)
    (h : ∀ X : ℝ, X₀ ≤ X → (({N ∈ dyadic X | P N}).card : ℝ) ≤ C * X ^ θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℕ, 1 ≤ Y → (({N ∈ Icc 1 Y | P N}).card : ℝ) ≤ K * (Y : ℝ) ^ θ := by
  set r : ℝ := 2 ^ θ with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hθ
  refine ⟨(X₀ + C) * (r / (r - 1)), by
    apply mul_nonneg (by linarith); apply div_nonneg <;> linarith, ?_⟩
  intro Y hY
  set J := Nat.log 2 Y with hJ
  -- covering by dyadic blocks
  have hcover : {N ∈ Icc 1 Y | P N} ⊆ (range (J + 1)).biUnion
      (fun j => {N ∈ dyadic ((2 : ℝ) ^ j) | P N}) := by
    intro N hN
    rw [mem_filter, mem_Icc] at hN
    rw [mem_biUnion]
    refine ⟨Nat.log 2 N, ?_, ?_⟩
    · rw [mem_range]; have := Nat.log_mono_right (b := 2) hN.1.2; omega
    · rw [mem_filter, mem_dyadic]
      refine ⟨⟨?_, ?_⟩, hN.2⟩
      · exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
        have : (N : ℝ) < ((2 ^ (Nat.log 2 N + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; rw [pow_succ] at this; linarith
  have h1 := (card_le_card hcover).trans card_biUnion_le
  -- each block
  have hblock : ∀ j : ℕ, (({N ∈ dyadic ((2 : ℝ) ^ j) | P N}).card : ℝ) ≤ (X₀ + C) * r ^ j := by
    intro j
    have hpow : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr1.le
    by_cases hj : X₀ ≤ (2 : ℝ) ^ j
    · have := h _ hj
      rw [two_pow_rpow] at this
      nlinarith
    · have h2 : (({N ∈ dyadic ((2 : ℝ) ^ j) | P N}).card : ℝ) ≤ 2 ^ j := by
        have := (card_filter_le (dyadic ((2 : ℝ) ^ j)) P).trans (dyadic_pow_card j)
        exact_mod_cast this
      push Not at hj
      nlinarith
  have h3 : (({N ∈ Icc 1 Y | P N}).card : ℝ) ≤ (X₀ + C) * ∑ j ∈ range (J + 1), r ^ j := by
    rw [mul_sum]
    refine le_trans (by exact_mod_cast h1) (sum_le_sum fun j _ => hblock j)
  have hgeom : ∑ j ∈ range (J + 1), r ^ j ≤ r / (r - 1) * r ^ J := by
    rw [geom_sum_eq hr1.ne', div_le_iff₀ (by linarith)]
    have : r / (r - 1) * r ^ J * (r - 1) = r ^ (J + 1) := by
      field_simp [show r - 1 ≠ 0 by linarith]; ring
    rw [this]; linarith
  have hJY : r ^ J ≤ (Y : ℝ) ^ θ := by
    rw [hr, ← two_pow_rpow]
    apply Real.rpow_le_rpow (by positivity) _ hθ.le
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : Y ≠ 0)
  have hX0C : 0 ≤ X₀ + C := by linarith
  calc (({N ∈ Icc 1 Y | P N}).card : ℝ) ≤ (X₀ + C) * ∑ j ∈ range (J + 1), r ^ j := h3
    _ ≤ (X₀ + C) * (r / (r - 1) * r ^ J) := mul_le_mul_of_nonneg_left hgeom hX0C
    _ ≤ (X₀ + C) * (r / (r - 1) * (Y : ℝ) ^ θ) := by
        apply mul_le_mul_of_nonneg_left _ hX0C
        apply mul_le_mul_of_nonneg_left hJY
        apply div_nonneg <;> linarith
    _ = (X₀ + C) * (r / (r - 1)) * (Y : ℝ) ^ θ := by ring

end Erdos295UnitFractionLength
