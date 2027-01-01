import Conjectures.ExcursionCoverage.TwoTimes
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Recurrence, and from positive probability to probability one -/

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace ExcursionCoverage

lemma noRet_forever : W {x | ∀ n, NoRet x n} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨m, hm⟩ := exists_U_lt (u := (ε : ℝ)) (by exact_mod_cast hε)
  rw [zero_add]
  calc W {x | ∀ n, NoRet x n} ≤ W {x | NoRet x (2 * m)} := measure_mono fun x hx => hx _
    _ = ENNReal.ofReal (U m) := by rw [← noRet_even, ofReal_measureReal]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hm.le
    _ = ε := ENNReal.ofReal_coe_nnreal

lemma meas_forever : MeasurableSet {x : ℕ → ℤ | ∀ n, NoRet x n} := by
  rw [ofPred_forall]; exact MeasurableSet.iInter fun n => (dep_noRet n).measurableSet

/-- The walk returns to zero infinitely often. -/
lemma recurrent : ∀ᵐ x ∂W, ∀ n, ∃ t, n ≤ t ∧ S x t = 0 := by
  have h1 : ∀ᵐ x ∂W, ∀ t, S x t = 0 → ∃ u, t < u ∧ S x u = 0 := by
    rw [ae_all_iff]; intro t
    have h2 : W ({x | S x t = 0} ∩ shift t ⁻¹' {x | ∀ n, NoRet x n}) = 0 := by
      rw [W_restart (dep_S fun s => s = 0) meas_forever, noRet_forever, mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx h0
    by_contra hc; push Not at hc
    refine hx ⟨h0, fun n i hi _ h => hc (t + i) (by omega) ?_⟩
    rw [S_add, h0, h, zero_add]
  filter_upwards [h1] with x hx n
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, h0⟩ := ih
    obtain ⟨u, hu, h0'⟩ := hx t h0
    exact ⟨u, by omega, h0'⟩

lemma past_mono {s t : ℕ} (h : s ≤ t) : past s ≤ past t :=
  biSup_mono fun _ hi => lt_of_lt_of_le hi h

/-- The events determined by finitely many steps. -/
def Cyl : Set (Set (ℕ → ℤ)) := {A | ∃ t, MeasurableSet[past t] A}

lemma cyl_algebra : IsSetAlgebra Cyl where
  empty_mem := ⟨0, @MeasurableSet.empty _ (past 0)⟩
  compl_mem := fun _ ⟨t, ht⟩ => ⟨t, @MeasurableSet.compl _ _ (past t) ht⟩
  union_mem := fun _ _ ⟨s, hs⟩ ⟨t, ht⟩ => ⟨max s t, @MeasurableSet.union _ (past (max s t)) _ _
    (past_mono (le_max_left s t) _ hs) (past_mono (le_max_right s t) _ ht)⟩

lemma cyl_gen : (inferInstance : MeasurableSpace (ℕ → ℤ)) = MeasurableSpace.generateFrom Cyl := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A ⟨t, ht⟩ => past_le t _ ht)
  refine iSup_le fun i => ?_
  intro A hA
  refine MeasurableSpace.measurableSet_generateFrom ⟨i + 1, ?_⟩
  exact le_iSup₂ (f := fun (j : ℕ) (_ : j ∈ Iio (i + 1)) =>
    MeasurableSpace.comap (fun x : ℕ → ℤ => x j) inferInstance) i (Nat.lt_succ_self i) _ hA

/-- If `G`, started afresh at any zero, forces `A`, then `A` is almost sure once `G` has positive
probability. -/
lemma zero_one {G A : Set (ℕ → ℤ)} (hG : MeasurableSet G) (hA : MeasurableSet A)
    (h : ∀ t x, S x t = 0 → shift t x ∈ G → x ∈ A) (hp : 0 < W.real G) : ∀ᵐ x ∂W, x ∈ A := by
  have key : ∀ B ∈ Cyl, W B * W G ≤ W (B ∩ A) := by
    rintro B ⟨n, hB⟩
    have hFZ : ∀ t, MeasurableSet (FZ n t) := fun t => (dep_FZ n t).measurableSet
    have hBm := past_le n _ hB
    have hcov : W B = ∑' t, W (B ∩ FZ n t) := by
      rw [← measure_iUnion (fun s t hst => (FZ_disjoint n hst).mono inter_subset_right inter_subset_right)
        fun t => hBm.inter (hFZ t), ← inter_iUnion]
      refine measure_congr ?_
      filter_upwards [recurrent] with x hx
      refine propext ⟨fun hxB => ⟨hxB, ?_⟩, fun hx => hx.1⟩
      refine mem_iUnion.2 ⟨Nat.find (hx n), (Nat.find_spec (hx n)).1, (Nat.find_spec (hx n)).2, ?_⟩
      exact fun u hu hut h0 => Nat.find_min (hx n) hut ⟨hu, h0⟩
    have h2 : ∀ t, W (B ∩ FZ n t) * W G = W ((B ∩ FZ n t) ∩ shift t ⁻¹' G) := by
      intro t
      by_cases hnt : n ≤ t
      · refine (W_restart_past ?_ hG).symm
        exact @MeasurableSet.inter _ (past t) _ _ (past_mono hnt _ hB) (dep_FZ n t).measurableSet_past
      · have : FZ n t = ∅ := by ext x; simp [FZ, hnt]
        simp [this]
    rw [hcov, ← ENNReal.tsum_mul_right]
    simp only [h2]
    rw [← measure_iUnion]
    · refine measure_mono (iUnion_subset fun t x hx => ⟨hx.1.1, h t x hx.1.2.2.1 hx.2⟩)
    · exact fun s t hst => (FZ_disjoint n hst).mono (fun x hx => hx.1.2) (fun x hx => hx.1.2)
    · exact fun t => (hBm.inter (hFZ t)).inter (measurable_shift t hG)
  have hdense := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (μ := W) cyl_algebra cyl_gen
  have h3 : W.real Aᶜ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    set g := W.real G with hg
    obtain ⟨B, hB, hlt⟩ := hdense.approx Aᶜ hA.compl (measure_ne_top _ _) (ε * g / (1 + g)) (by positivity)
    have hlt' : W.real (Aᶜ ∆ B) ≤ ε * g / (1 + g) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hlt.le
    have k1 : W.real B * g ≤ W.real (Aᶜ ∆ B) := by
      have k2 := ENNReal.toReal_mono (measure_ne_top _ _) (key B hB)
      rw [ENNReal.toReal_mul] at k2
      exact k2.trans (measureReal_mono fun x hx => Or.inr ⟨hx.1, fun h => h hx.2⟩)
    have k3 : W.real Aᶜ ≤ W.real B + W.real (Aᶜ ∆ B) := by
      refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr (Or.inl ⟨hx, hxB⟩)
    have k4 : W.real Aᶜ * g ≤ (1 + g) * (ε * g / (1 + g)) := by
      calc _ ≤ (W.real B + W.real (Aᶜ ∆ B)) * g := by gcongr
        _ = W.real B * g + g * W.real (Aᶜ ∆ B) := by ring
        _ ≤ W.real (Aᶜ ∆ B) + g * W.real (Aᶜ ∆ B) := by gcongr
        _ = (1 + g) * W.real (Aᶜ ∆ B) := by ring
        _ ≤ _ := by gcongr
    rw [mul_div_cancel₀ _ (by positivity : (1 + g) ≠ 0)] at k4
    rw [zero_add]; exact le_of_mul_le_mul_right k4 hp
  have h4 : W Aᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3
  exact h4

end ExcursionCoverage
