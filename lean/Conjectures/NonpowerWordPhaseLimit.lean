import Conjectures.NonpowerWordUnion

/-! The phase lemma for arbitrary fixed positive non-power words on two letters.
The exceptional event quantifies over colorings inside the probability. -/

namespace FerayNonpower

open Finset Filter Topology
open scoped Classical
noncomputable section

private theorem log_affine_div (m : ℕ) :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) * m + 1) / N) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    simp
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n : ℕ => (n : ℝ) * m + 1) atTop atTop :=
    (hn.atTop_mul_const (show (0 : ℝ) < m by positivity)).atTop_add tendsto_const_nhds
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) * m + 1) / n) atTop (𝓝 (m : ℝ)) := by
    have h := (tendsto_const_nhds (x := (m : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    rw [add_div, mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  have aux := hlog.mul hratio
  rw [zero_mul] at aux
  refine aux.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, id_eq]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

theorem typeBound_tendsto_zero (m B : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun N => typeBound N m B δ) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (n + 1 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [Nat.cast_one, mul_one] using log_affine_div 1
  have h2 := ((log_affine_div m).const_mul (B : ℝ)).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn).add h1).const_mul (m : ℝ))
  have h := (((h1.const_mul (m : ℝ)).add (h2.const_mul 2)).sub
    (tendsto_const_nhds (x := δ)))
  simp only [mul_zero, add_zero, zero_sub] at h
  have hb := hn.atTop_mul_neg (neg_lt_zero.mpr hd) h
  refine (Real.tendsto_exp_atBot.comp hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hpos
  simp only [Function.comp_apply, typeBound, testCost]
  have ne : (n : ℝ) ≠ 0 := by positivity
  conv_rhs => lhs; rw [← Real.exp_log (show (0 : ℝ) < (n + 1 : ℝ) ^ m by positivity), Real.log_pow]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem badArray_size {I C V : Type*} [Fintype I] [Fintype C] [Fintype V]
    [Nonempty V] (w : I → Bool) (step : Equiv.Perm I) (B : ℕ) (δ : ℝ) :
    fraction (BadArray (V := V) C w step B δ) ≤
      typeBound (Fintype.card V) (Fintype.card C ^ Fintype.card I) B δ := by
  simpa only [Fintype.card_fun] using badArray_bound (C := C) (V := V) w step B δ

variable {n : ℕ} [NeZero n]

/-- For a given pair of generators, some almost invariant coloring violates
the claimed total variation estimate. The coloring can depend on the pair. -/
def PhaseException (C : Type*) [Fintype C] (w : Fin n → Bool) (B : ℕ) (ε : ℝ)
    {V : Type*} [Fintype V] (g : Bool → Equiv.Perm V) : Prop :=
  ∃ (c : V → C) (E : Finset V), E.card ≤ B ∧
    (∀ x ∉ E, c (prefixPerm w g n x) = c x) ∧ ε ≤ phaseDistance (empirical (phaseArray w g c)) 0

/-- Fraction of pairs in the exceptional event, for arbitrary vertex sets. -/
def exceptionFraction (C V : Type*) [Fintype C] [Fintype V]
    (w : Fin n → Bool) (B : ℕ) (ε : ℝ) : ℝ :=
  fraction (PhaseException (V := V) C w B ε)

theorem phase_estimate (C : Type*) [Fintype C] [Nonempty C]
    {w : Fin n → Bool} (hw : NonPower w) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type*) [Fintype V] [Nonempty V],
      (B : ℝ) / Fintype.card V ≤ δ →
        exceptionFraction C V w B ε ≤
          typeBound (Fintype.card V) (Fintype.card C ^ n) B δ := by
  obtain ⟨δ,hδ,hs⟩ := phaseArray_stability (C := C) hw he
  refine ⟨δ,hδ,?_⟩
  intro V _ _ hB
  have hb := badArray_size (C := C) (V := V) w (finRotate n) B δ
  rw [Fintype.card_fin] at hb
  unfold exceptionFraction
  refine le_trans (fraction_mono ?_) hb
  rintro g ⟨c,E,hE,hc,hfar⟩
  refine ⟨phaseArray w g c, ?_, ?_⟩
  · have hsmall : (E.card : ℝ) / Fintype.card V ≤ δ :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hE) (by positivity)).trans hB
    exact le_of_not_gt fun hlt => hfar.not_gt (hs g c E hc hsmall hlt.le)
  · intro b
    obtain ⟨D,hD,h⟩ := phaseArray_admissible w g c E hc b
    exact ⟨D,hD.trans hE,h⟩

theorem exceptionFraction_nonneg (C V : Type*) [Fintype C] [Fintype V]
    (w : Fin n → Bool) (B : ℕ) (ε : ℝ) : 0 ≤ exceptionFraction C V w B ε :=
  fraction_nonneg _

/-- The fraction of pairs of permutations with even one exceptional coloring
tends to zero. Both generators are uniform and independent. -/
theorem phase_lemma (C : Type*) [Fintype C] [Nonempty C]
    {w : Fin n → Bool} (hw : NonPower w) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => exceptionFraction C (Fin N) w B ε) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hs⟩ := phase_estimate C hw B he
  have small : Tendsto (fun N : ℕ => (B : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (typeBound_tendsto_zero (Fintype.card C ^ n) B hδ)
    (Eventually.of_forall fun N => exceptionFraction_nonneg C (Fin N) w B ε) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), small.eventually (gt_mem_nhds hδ)] with N hN hB
  have : NeZero N := ⟨hN.ne'⟩
  have hb := hs (Fin N)
  rw [Fintype.card_fin] at hb
  exact hb hB.le

end
end FerayNonpower
