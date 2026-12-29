import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Prékopa–Leindler inequality

`prekopa_leindler` is the inequality for measurable functions `(Fin n → ℝ) → ℝ≥0∞`.  The proof
starts from the one-dimensional Brunn–Minkowski inequality and uses induction on the dimension.
-/

namespace PachSelectionConstant

open MeasureTheory Set
open scoped ENNReal

theorem volume_affine_preimage {l : ℝ} (hl : 0 < l) (c : ℝ) (A : Set ℝ) :
    volume {z : ℝ | l⁻¹ * (z + -c) ∈ A} = ENNReal.ofReal l * volume A := by
  have h1 : {z : ℝ | l⁻¹ * (z + -c) ∈ A} = (fun z => z + -c) ⁻¹' ((fun z => l⁻¹ * z) ⁻¹' A) := rfl
  rw [h1, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hl.ne'), inv_inv,
    abs_of_pos hl]

theorem brunn_minkowski_compact {A B C : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (h : ∀ a ∈ A, ∀ b ∈ B, l * a + m * b ∈ C) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal m * volume B ≤ volume C := by
  obtain ⟨a, haA, ha⟩ := hA.exists_isGreatest hA0
  obtain ⟨b, hbB, hb⟩ := hB.exists_isLeast hB0
  rw [← volume_affine_preimage hl (m * b) A, ← volume_affine_preimage hm (l * a) B]
  set A' := {z : ℝ | l⁻¹ * (z + -(m * b)) ∈ A}
  set B' := {z : ℝ | m⁻¹ * (z + -(l * a)) ∈ B}
  have hB'm : MeasurableSet B' :=
    (show Measurable fun z : ℝ => m⁻¹ * (z + -(l * a)) by fun_prop) hB.measurableSet
  have h1 : volume B' = volume (B' \ {l * a + m * b}) :=
    (measure_sdiff_null (by simp)).symm
  rw [h1, ← measure_union _ (hB'm.diff (measurableSet_singleton _))]
  · refine measure_mono ?_
    rintro z (hz | ⟨hz, -⟩)
    · have := h _ hz _ hbB
      have e : l * (l⁻¹ * (z + -(m * b))) + m * b = z := by field_simp; ring
      rwa [e] at this
    · have := h _ haA _ hz
      have e : l * a + m * (m⁻¹ * (z + -(l * a))) = z := by field_simp; ring
      rwa [e] at this
  · rw [Set.disjoint_left]
    rintro z hz ⟨hz', hne⟩
    have h2 := mul_le_mul_of_nonneg_left (ha hz) hl.le
    have h3 := mul_le_mul_of_nonneg_left (hb hz') hm.le
    rw [mul_inv_cancel_left₀ hl.ne'] at h2
    rw [mul_inv_cancel_left₀ hm.ne'] at h3
    exact hne (mem_singleton_iff.2 (by linarith))

theorem mul_add_le_of_forall_lt {l x y c : ℝ≥0∞} (h0 : y ≤ c) (h : ∀ r < x, l * r + y ≤ c) :
    l * x + y ≤ c := by
  by_cases hy : y = ∞
  · subst hy; simp [top_le_iff.1 h0]
  suffices h3 : l * x ≤ c - y from
    (add_le_add_left h3 y).trans (tsub_add_cancel_of_le h0).le
  have h1 : ∀ r < x, l * r ≤ c - y := fun r hr => ENNReal.le_sub_of_add_le_right hy (h r hr)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hc : c = ∞
  · rw [hc, ENNReal.top_sub hy]
    exact le_top
  by_cases hl : l = 0
  · simp [hl]
  have h2 : x ≤ (c - y) / l := le_of_forall_lt_imp_le_of_dense fun r hr => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl) (Or.inr ?_), mul_comm]
    · exact h1 r hr
    · exact ne_top_of_le_ne_top hc tsub_le_self
  exact (mul_le_mul_right h2 l).trans ENNReal.mul_div_le

theorem brunn_minkowski_real {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (h : ∀ a ∈ A, ∀ b ∈ B, l * a + m * b ∈ C) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal m * volume B ≤ volume C := by
  obtain ⟨a, ha⟩ := hA0
  obtain ⟨b, hb⟩ := hB0
  have key : ∀ K ⊆ A, IsCompact K → ∀ L ⊆ B, IsCompact L →
      ENNReal.ofReal l * volume K + ENNReal.ofReal m * volume L ≤ volume C := by
    intro K hK hKc L hL hLc
    refine le_trans ?_ (brunn_minkowski_compact (hKc.insert a) (hLc.insert b) (insert_nonempty _ _)
      (insert_nonempty _ _) hl hm fun x hx y hy => h x (insert_subset ha hK hx) y
        (insert_subset hb hL hy))
    gcongr <;> exact subset_insert _ _
  have step : ∀ L ⊆ B, IsCompact L →
      ENNReal.ofReal l * volume A + ENNReal.ofReal m * volume L ≤ volume C := by
    intro L hL hLc
    refine mul_add_le_of_forall_lt (by simpa using key ∅ (empty_subset _) isCompact_empty L hL hLc)
      fun r hr => ?_
    obtain ⟨K, hK, hKc, hr'⟩ := hA.exists_lt_isCompact hr
    exact le_trans (by gcongr) (key K hK hKc L hL hLc)
  rw [add_comm]
  refine mul_add_le_of_forall_lt (by simpa using step ∅ (empty_subset _) isCompact_empty)
    fun r hr => ?_
  obtain ⟨L, hL, hLc, hr'⟩ := hB.exists_lt_isCompact hr
  rw [add_comm]
  exact le_trans (by gcongr) (step L hL hLc)

theorem lintegral_eq_levels {F : ℝ → ℝ≥0∞} (hF : Measurable F) (h1 : ∀ x, F x ≤ 1) :
    ∫⁻ x, F x = ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < F x} := by
  have hne : ∀ x, F x ≠ ∞ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
  have := lintegral_eq_lintegral_meas_lt (volume : Measure ℝ) (f := fun x => (F x).toReal)
    (Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg) hF.ennreal_toReal.aemeasurable
  simp only [ENNReal.ofReal_toReal (hne _)] at this
  rw [this]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hne _)]

/-- The one-dimensional inequality for functions with supremum one. -/
theorem prekopa_normalized {F G H : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (hF1 : ⨆ x, F x = 1) (hG1 : ⨆ x, G x = 1) (hH1 : ∀ x, H x ≤ 1)
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (hlm : l + m = 1)
    (h : ∀ x y, F x ^ l * G y ^ m ≤ H (l * x + m * y)) :
    (∫⁻ x, F x) ^ l * (∫⁻ x, G x) ^ m ≤ ∫⁻ x, H x := by
  have hF1' : ∀ x, F x ≤ 1 := fun x => hF1 ▸ le_iSup F x
  have hG1' : ∀ x, G x ≤ 1 := fun x => hG1 ▸ le_iSup G x
  have hAM := ENNReal.geom_mean_le_arith_mean2_weighted l.toNNReal m.toNNReal (∫⁻ x, F x)
    (∫⁻ x, G x) (by rw [← Real.toNNReal_add hl.le hm.le, hlm, Real.toNNReal_one])
  rw [Real.coe_toNNReal _ hl.le, Real.coe_toNNReal _ hm.le] at hAM
  refine hAM.trans ?_
  change ENNReal.ofReal l * _ + ENNReal.ofReal m * _ ≤ _
  rw [lintegral_eq_levels hF hF1', lintegral_eq_levels hG hG1', lintegral_eq_levels hH hH1]
  have hanti : ∀ F : ℝ → ℝ≥0∞, Measurable fun t : ℝ => volume {x | ENNReal.ofReal t < F x} :=
    fun F => Antitone.measurable fun s t hst => measure_mono fun x hx =>
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx
  rw [← lintegral_const_mul _ (hanti F), ← lintegral_const_mul _ (hanti G),
    ← lintegral_add_left ((hanti F).const_mul _)]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  by_cases ht1 : t < 1
  · have ht' : ENNReal.ofReal t < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ht1
    obtain ⟨x0, hx0⟩ := lt_iSup_iff.1 (hF1 ▸ ht')
    obtain ⟨y0, hy0⟩ := lt_iSup_iff.1 (hG1 ▸ ht')
    refine brunn_minkowski_real (measurableSet_lt measurable_const hF)
      (measurableSet_lt measurable_const hG) ⟨x0, hx0⟩ ⟨y0, hy0⟩ hl hm fun x hx y hy => ?_
    refine lt_of_lt_of_le ?_ (h x y)
    have e : ENNReal.ofReal t = ENNReal.ofReal t ^ l * ENNReal.ofReal t ^ m := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hl.le hm.le, hlm, ENNReal.rpow_one]
    rw [e]
    exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx hl) (ENNReal.rpow_lt_rpow hy hm)
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (not_lt.1 ht1)
    have e1 : {x | ENNReal.ofReal t < F x} = ∅ := by
      ext x; simpa using (hF1' x).trans h1
    have e2 : {x | ENNReal.ofReal t < G x} = ∅ := by
      ext x; simpa using (hG1' x).trans h1
    simp [e1, e2]

theorem prekopa_bounded {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hfb : ⨆ x, f x ≠ ∞) (hgb : ⨆ x, g x ≠ ∞)
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (hlm : l + m = 1)
    (H : ∀ x y, f x ^ l * g y ^ m ≤ h (l * x + m * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ m ≤ ∫⁻ x, h x := by
  set a := ⨆ x, f x with ha
  set b := ⨆ x, g x with hb
  by_cases ha0 : a = 0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (ha0 ▸ le_iSup f x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl]
  by_cases hb0 : b = 0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (hb0 ▸ le_iSup g x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hm]
  set c := a ^ l * b ^ m with hc
  have hal : a ^ l ≠ 0 ∧ a ^ l ≠ ∞ :=
    ⟨by simp [ha0, hfb], ENNReal.rpow_ne_top_of_nonneg hl.le hfb⟩
  have hbm : b ^ m ≠ 0 ∧ b ^ m ≠ ∞ :=
    ⟨by simp [hb0, hgb], ENNReal.rpow_ne_top_of_nonneg hm.le hgb⟩
  have hc0 : c ≠ 0 := mul_ne_zero hal.1 hbm.1
  have hct : c ≠ ∞ := ENNReal.mul_ne_top hal.2 hbm.2
  have hF1 : ∀ x, a⁻¹ * f x ≤ 1 := fun x => by
    rw [← ENNReal.inv_mul_cancel ha0 hfb]; gcongr; exact le_iSup f x
  have hG1 : ∀ x, b⁻¹ * g x ≤ 1 := fun x => by
    rw [← ENNReal.inv_mul_cancel hb0 hgb]; gcongr; exact le_iSup g x
  have key := prekopa_normalized (F := fun x => a⁻¹ * f x) (G := fun x => b⁻¹ * g x)
    (H := fun x => min (c⁻¹ * h x) 1) (hf.const_mul _) (hg.const_mul _)
    ((hh.const_mul _).min measurable_const)
    (by rw [← ENNReal.mul_iSup, ← ha, ENNReal.inv_mul_cancel ha0 hfb])
    (by rw [← ENNReal.mul_iSup, ← hb, ENNReal.inv_mul_cancel hb0 hgb])
    (fun x => min_le_right _ _) hl hm hlm (fun x y => by
      refine le_min ?_ ?_
      · rw [ENNReal.mul_rpow_of_nonneg _ _ hl.le, ENNReal.mul_rpow_of_nonneg _ _ hm.le,
          ENNReal.inv_rpow, ENNReal.inv_rpow, mul_mul_mul_comm,
          ← ENNReal.mul_inv (Or.inl hal.1) (Or.inl hal.2)]
        gcongr
        exact H x y
      · exact mul_le_one' (ENNReal.rpow_le_one (hF1 x) hl.le) (ENNReal.rpow_le_one (hG1 y) hm.le))
  have h2 : ∫⁻ x, min (c⁻¹ * h x) 1 ≤ c⁻¹ * ∫⁻ x, h x := by
    rw [← lintegral_const_mul _ hh]
    exact lintegral_mono fun x => min_le_left _ _
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, ENNReal.mul_rpow_of_nonneg _ _ hl.le,
    ENNReal.mul_rpow_of_nonneg _ _ hm.le, ENNReal.inv_rpow, ENNReal.inv_rpow, mul_mul_mul_comm,
    ← ENNReal.mul_inv (Or.inl hal.1) (Or.inl hal.2)] at key
  have h3 := mul_le_mul_right (key.trans h2) c
  rwa [← mul_assoc, ← mul_assoc c, ENNReal.mul_inv_cancel hc0 hct, one_mul, one_mul] at h3

theorem lintegral_eq_iSup_min {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ⨆ N : ℕ, ∫⁻ x, min (f x) N := by
  rw [← lintegral_iSup (fun N => hf.min measurable_const) fun N M hNM x => by
    dsimp only
    gcongr]
  congr 1
  funext x
  refine le_antisymm ?_ (iSup_le fun N => min_le_left _ _)
  by_cases hx : f x = ∞
  · rw [hx]
    simp [ENNReal.iSup_natCast]
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx
    exact le_iSup_of_le N (le_min le_rfl hN.le)

/-- The one-dimensional Prékopa–Leindler inequality. -/
theorem prekopa_real {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (hlm : l + m = 1)
    (H : ∀ x y, f x ^ l * g y ^ m ≤ h (l * x + m * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ m ≤ ∫⁻ x, h x := by
  have hs : ∀ (r : ℝ) (_ : 0 < r) (u : ℕ → ℝ≥0∞), (⨆ N, u N) ^ r = ⨆ N, u N ^ r := fun r hr u =>
    (ENNReal.orderIsoRpow r hr).map_iSup u
  have hsup : ∀ (f : ℝ → ℝ≥0∞) (N : ℕ), ⨆ x, min (f x) (N : ℝ≥0∞) ≠ ∞ := fun f N =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (iSup_le fun x => min_le_right _ _)
  rw [lintegral_eq_iSup_min hf, lintegral_eq_iSup_min hg, hs l hl, hs m hm, ENNReal.iSup_mul]
  refine iSup_le fun N => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun M => ?_
  refine prekopa_bounded (hf.min measurable_const) (hg.min measurable_const) hh (hsup f N)
    (hsup g M) hl hm hlm fun x y => le_trans ?_ (H x y)
  gcongr <;> exact min_le_left _ _

/-- **The Prékopa–Leindler inequality.** -/
theorem prekopa_leindler : ∀ {n : ℕ} {f g h : (Fin n → ℝ) → ℝ≥0∞}, Measurable f → Measurable g →
    Measurable h → ∀ {l m : ℝ}, 0 < l → 0 < m → l + m = 1 →
    (∀ x y, f x ^ l * g y ^ m ≤ h (l • x + m • y)) →
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ m ≤ ∫⁻ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h _ _ _ l m _ _ _ H
    simp only [lintegral_unique]
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [← Set.pi_univ univ, volume_pi_pi]; simp
    rw [hv, mul_one, mul_one, mul_one]
    refine (H _ _).trans (le_of_eq (congrArg h (Subsingleton.elim _ _)))
  | succ n ih =>
    intro f g h hf hg hh l m hl hm hlm H
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hcons : Measurable fun q : ℝ × (Fin n → ℝ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]; fun_prop
    have hfub : ∀ {f : (Fin (n + 1) → ℝ) → ℝ≥0∞}, Measurable f →
        ∫⁻ x, f x = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, f (Fin.cons s y) := by
      intro f hf
      have h1 : ∀ q : ℝ × (Fin n → ℝ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm q =
            Fin.cons q.1 q.2 := fun q => by
        change Fin.insertNth (α := fun _ => ℝ) 0 q.1 q.2 = _
        rw [Fin.insertNth_zero']
      rw [← hmp.lintegral_comp hf, Measure.volume_eq_prod]
      simp only [h1]
      exact lintegral_prod _ (hf.comp hcons).aemeasurable
    rw [hfub hf, hfub hg, hfub hh]
    refine prekopa_real (hf.comp hcons).lintegral_prod_right' (hg.comp hcons).lintegral_prod_right'
      (hh.comp hcons).lintegral_prod_right' hl hm hlm fun s t => ?_
    refine ih (hf.comp (hcons.comp measurable_prodMk_left))
      (hg.comp (hcons.comp measurable_prodMk_left))
      (hh.comp (hcons.comp measurable_prodMk_left)) hl hm hlm fun x y => ?_
    refine (H _ _).trans (le_of_eq ?_)
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end PachSelectionConstant
