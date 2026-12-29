import Conjectures.NormalityBeyondPisot.GreedyEntropy
import Conjectures.NormalityBeyondPisot.StationaryInfo

/-!
# Kolmogorov–Sinai entropy of the greedy map

The entropy of a measure preserving map is the supremum of the entropy rates of its finite
measurable partitions. The partition into greedy digits generates.
-/

open MeasureTheory Filter Topology Set Real
open PisotRajchmanNormality
open scoped ENNReal

namespace NormalityBeyondPisot

/-- **The Kolmogorov–Sinai entropy** of the map `T` for the probability `ν`, in nats. A finite
measurable partition is a measurable map `D` to a finite set of labels, its rate is the infimum
over `m ≥ 1` of `H (D, D ∘ T, …, D ∘ T^(m-1)) / m`, which is also the limit. -/
noncomputable def ksEntropy {X : Type*} [MeasurableSpace X] (T : X → X) (ν : Measure X) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (D : X → Fin n) (_ : Measurable D), ⨅ m : ℕ,
    ENNReal.ofReal (H ν ⊥ (block T D (m + 1)) / (m + 1 : ℕ))

lemma measurable_limsup_real {Ω : Type*} {_ : MeasurableSpace Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => limsup (fun n => f n x) atTop := Measurable.limsup hf

lemma exists_of_ksEntropy_pos {X : Type*} [MeasurableSpace X] {T : X → X} {ν : Measure X}
    (h : 0 < ksEntropy T ν) : ∃ (n : ℕ) (D : X → Fin n) (c : ℝ), Measurable D ∧ 0 < c ∧
      ∀ m : ℕ, c ≤ H ν ⊥ (block T D (m + 1)) / (m + 1 : ℕ) := by
  obtain ⟨n, h1⟩ := lt_iSup_iff.1 h
  obtain ⟨D, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hD, h3⟩ := lt_iSup_iff.1 h2
  obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
  refine ⟨n, D, c, hD, by exact_mod_cast hc0, fun m => ?_⟩
  have h4 := hc.le.trans (iInf_le _ m)
  have h5 : (0 : ℝ) < c := by exact_mod_cast hc0
  rw [← ENNReal.ofReal_coe_nnreal] at h4
  by_contra h6
  rcases le_or_gt (H ν ⊥ (block T D (m + 1)) / (m + 1 : ℕ)) 0 with h7 | h7
  · rw [ENNReal.ofReal_eq_zero.2 h7, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h4
    linarith
  · exact h6 ((ENNReal.ofReal_le_ofReal_iff h7.le).1 h4)

variable {a : ℝ} (ha : 1 < a) {ν : Measure ℝ} [IsProbabilityMeasure ν]
  (h01 : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1)
include ha h01

/-- **The digits generate**: the uncertainty of any partition given many digits is small. -/
lemma tendsto_H_digits {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {D : ℝ → ι} (hD : Measurable D) : Tendsto (fun n : ℕ =>
      H ν (MeasurableSpace.comap (block (greedy a) (digit a) n) inferInstance) D) atTop (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  have hBm := measurable_block (measurable_greedy a) (measurable_digit a)
  set 𝓕 : ℕ → MeasurableSpace ℝ := fun n =>
    MeasurableSpace.comap (block (greedy a) (digit a) n) inferInstance with h𝓕
  have hmono : Monotone 𝓕 := monotone_nat_of_le_succ fun n =>
    block_shift_le (S := greedy a) (D := digit a) (i := 0) (d := n) (j := n + 1) (by omega)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    { seq := 𝓕, mono' := hmono, le' := fun n => (hBm n).comap_le }
  have h1 := tendsto_H (P := ν) ℱ hD
  have h𝓕le : ⨆ n, 𝓕 n ≤ (inferInstance : MeasurableSpace ℝ) := iSup_le fun n => (hBm n).comap_le
  have h2 : H ν (⨆ n, 𝓕 n) D = 0 := by
    refine le_antisymm ?_ (H_nonneg h𝓕le hD)
    set v : ℕ → ℝ → ℝ := fun n x => blockVal a n (block (greedy a) (digit a) n x)
    have hvm : ∀ n, Measurable[⨆ n, 𝓕 n] (v n) := fun n =>
      ((measurable_of_countable (blockVal a n)).comp (comap_measurable _)).mono (le_iSup 𝓕 n) le_rfl
    set t : ℝ → ℝ := fun x => limsup (fun n => v n x) atTop with ht
    have htm : Measurable[⨆ n, 𝓕 n] t := measurable_limsup_real hvm
    have hae : (id : ℝ → ℝ) =ᵐ[ν] t := by
      filter_upwards [h01] with x hx
      have h3 : Tendsto (fun n => v n x) atTop (𝓝 x) := by
        have h4 : Tendsto (fun n : ℕ => (a⁻¹) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
        have h5 : Tendsto (fun n : ℕ => x - (a⁻¹) ^ n) atTop (𝓝 (x - 0)) := h4.const_sub x
        rw [sub_zero] at h5
        have h6 : ∀ n : ℕ, v n x = x - (a⁻¹) ^ n * (greedy a)^[n] x := fun n => blockVal_block ha n hx
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h5 tendsto_const_nhds (fun n => ?_) fun n => ?_
        · rw [h6]
          have h7 := iterate_mem_Ico a hx n
          have h8 : 0 < (a⁻¹) ^ n := by positivity
          simp only; nlinarith [h7.2]
        · rw [h6]
          have h7 := iterate_mem_Ico a hx n
          have h8 : 0 < (a⁻¹) ^ n := by positivity
          simp only; nlinarith [h7.1]
      exact h3.limsup_eq.symm
    have h4 := H_sup_congr (P := ν) (m := ⊥) bot_le hD measurable_id (htm.mono h𝓕le le_rfl) hae
    rw [bot_sup_eq, bot_sup_eq, MeasurableSpace.comap_id, H_eq_zero le_rfl hD] at h4
    rw [h4]
    exact H_anti htm.comap_le h𝓕le hD
  have e : (⨆ n, ℱ n : MeasurableSpace ℝ) = ⨆ n, 𝓕 n := rfl
  rw [e, h2] at h1
  exact h1

/-- **The rate of the digits is maximal**: a lower bound for the entropy rate of some partition is a
lower bound for the limit of the rates of the digits. -/
theorem le_digit_rate (hinv : MeasurePreserving (greedy a) ν ν) {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {D : ℝ → ι} (hD : Measurable D) {c h : ℝ}
    (hc : ∀ m : ℕ, c ≤ H ν ⊥ (block (greedy a) D (m + 1)) / (m + 1 : ℕ))
    (hh : Tendsto (fun m : ℕ => H ν ⊥ (block (greedy a) (digit a) m) / m) atTop (𝓝 h)) : c ≤ h := by
  have hTm := measurable_greedy a
  have hBm := measurable_block hTm (measurable_digit a)
  have hBD := measurable_block hTm hD
  have hle : ∀ n, MeasurableSpace.comap (block (greedy a) (digit a) n) inferInstance
      ≤ (inferInstance : MeasurableSpace ℝ) := fun n => (hBm n).comap_le
  set δ : ℕ → ℝ := fun n => H ν (MeasurableSpace.comap (block (greedy a) (digit a) n) inferInstance) D with hδ
  have key : ∀ n m : ℕ, H ν ⊥ (block (greedy a) D m) ≤ H ν ⊥ (block (greedy a) (digit a) (m + n)) + m * δ n := by
    intro n m
    refine (H_le_add bot_le (hBm (m + n)) (hBD m)).trans ?_
    rw [bot_sup_eq]
    gcongr
    rw [H_block hTm hD (hle _) m]
    have h1 : ∀ j ∈ Finset.range m, H ν (MeasurableSpace.comap (block (greedy a) (digit a) (m + n)) inferInstance
        ⊔ MeasurableSpace.comap (block (greedy a) D j) inferInstance) (fun ω => D ((greedy a)^[j] ω)) ≤ δ n := by
      intro j hj
      have hjm := Finset.mem_range.1 hj
      have hDj : Measurable fun ω => D ((greedy a)^[j] ω) := hD.comp (hTm.iterate j)
      rw [hδ]
      simp only
      rw [← H_comap (hinv.iterate j) (hle n) hD, MeasurableSpace.comap_comp]
      refine H_anti (le_trans ?_ le_sup_left) (sup_le (hle _) (hBD j).comap_le) hDj
      exact block_shift_le (S := greedy a) (D := digit a) (i := j) (d := n) (j := m + n) (by omega)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
  have hstep : ∀ n, c ≤ h + δ n := by
    intro n
    have h1 : Tendsto (fun m : ℕ => H ν ⊥ (block (greedy a) (digit a) (m + 1 + n)) / (m + 1 + n : ℕ)
        * ((m + 1 + n : ℕ) / (m + 1 : ℕ)) + δ n) atTop (𝓝 (h * 1 + δ n)) := by
      refine (Tendsto.mul ?_ ?_).add_const _
      · have : Tendsto (fun m : ℕ => m + 1 + n) atTop atTop := by
          simpa [add_assoc] using tendsto_add_atTop_nat (1 + n)
        exact hh.comp this
      · have h2 : Tendsto (fun m : ℕ => 1 + (n : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 + n * 0)) :=
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop.const_mul _).const_add _
        rw [mul_zero, add_zero] at h2
        refine h2.congr fun m => ?_
        push_cast; field_simp
    rw [mul_one] at h1
    refine ge_of_tendsto' h1 fun m => (hc m).trans ?_
    have h3 := key n (m + 1)
    have h4 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h5 : (0 : ℝ) < (m + 1 + n : ℕ) := by positivity
    rw [div_le_iff₀ h4]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have h2 : Tendsto (fun n => h + δ n) atTop (𝓝 (h + 0)) := (tendsto_H_digits ha h01 hD).const_add h
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 hstep

end NormalityBeyondPisot
