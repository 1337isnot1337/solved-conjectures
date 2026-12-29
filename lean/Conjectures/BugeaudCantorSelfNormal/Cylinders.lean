import Conjectures.BugeaudCantorSelfNormal.Reduce

/-!
# Digit cylinders determine a measure

Sets defined by finitely many greedy digits are Borel, and two probabilities on `[0, 1)` that agree
on all cylinders are equal.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ}

/-- Conditions on the first `n` digits are Borel. -/
lemma measurableSet_digs (b : ℝ) (n : ℕ) : ∀ S : Set (List ℕ), MeasurableSet {x | digs b n x ∈ S} := by
  induction n with
  | zero => intro S; simp [digs]
  | succ n ih =>
    intro S
    have h : {x | digs b (n + 1) x ∈ S} = ⋃ a : ℕ, (fun x => ⌊b * x⌋₊) ⁻¹' {a} ∩
        greedy b ⁻¹' {y | digs b n y ∈ {l | a :: l ∈ S}} := by
      ext x; simp [digs]
    rw [h]
    refine MeasurableSet.iUnion fun a => ?_
    exact ((by fun_prop : Measurable fun x => ⌊b * x⌋₊) (measurableSet_singleton a)).inter
      ((measurable_greedy b) (ih _))

/-- Probabilities on `[0, 1)` that agree on cylinders agree on conditions on `n` digits. -/
lemma measure_digs_eq {ν P : Measure ℝ} (hν : ν (Ico (0 : ℝ) 1)ᶜ = 0) (hP : P (Ico (0 : ℝ) 1)ᶜ = 0)
    (hb : 1 < b) (h : ∀ w, ν (cyl b w) = P (cyl b w)) (n : ℕ) (S : Set (List ℕ)) :
    ν {x | digs b n x ∈ S} = P {x | digs b n x ∈ S} := by
  have key : ∀ {ρ : Measure ℝ}, ρ (Ico (0 : ℝ) 1)ᶜ = 0 →
      ρ {x | digs b n x ∈ S} = ∑' w : {w : List ℕ // w.length = n ∧ w ∈ S}, ρ (cyl b w) := by
    intro ρ hρ
    rw [← measure_iUnion]
    · rw [← measure_inter_conull' (t := Ico (0 : ℝ) 1)
        (measure_mono_null (fun x hx => hx.2) hρ)]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, cyl, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, ⟨length_digs b n x, h1⟩, h2, by rw [length_digs]⟩
      · rintro ⟨w, ⟨h1, h2⟩, h3, h4⟩; rw [h1] at h4; exact ⟨h4 ▸ h2, h3⟩
    · rintro ⟨w, hw, _⟩ ⟨w', hw', _⟩ hne
      refine Set.disjoint_left.2 fun x hx hx' => hne (Subtype.ext ?_)
      have h1 := hx.2
      have h2 := hx'.2
      simp only at h1 h2 ⊢
      rw [hw] at h1; rw [hw'] at h2
      exact h1.symm.trans h2
    · exact fun w => measurableSet_cyl hb _
  rw [key hν, key hP]
  exact tsum_congr fun w => h _

/-- **Cylinders determine probabilities on `[0, 1)`.** -/
theorem ext_cyl {ν P : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure P] (hb : 1 < b)
    (hν : ν (Ico (0 : ℝ) 1)ᶜ = 0) (hP : P (Ico (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ w, w ≠ [] → ν (cyl b w) = P (cyl b w)) : ν = P := by
  have hb0 : 0 < b := by linarith
  have h' : ∀ w, ν (cyl b w) = P (cyl b w) := by
    intro w
    by_cases hw : w = []
    · subst hw
      have h1 : cyl b [] = Ico 0 1 := by ext; simp [cyl, digs]
      rw [h1, (prob_compl_eq_zero_iff measurableSet_Ico).1 hν,
        (prob_compl_eq_zero_iff measurableSet_Ico).1 hP]
    · exact h w hw
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hred : ∀ {ρ : Measure ℝ}, ρ (Ico (0 : ℝ) 1)ᶜ = 0 → ρ (Iic x) = ρ (Iic x ∩ Ico 0 1) :=
    fun hρ => (measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hρ)).symm
  rw [hred hν, hred hP]
  rcases lt_or_ge x 0 with hx0 | hx0
  · have : Iic x ∩ Ico (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun y hy => by linarith [hy.2.1, mem_Iic.1 hy.1]
    rw [this, measure_empty, measure_empty]
  rcases le_or_gt 1 x with hx1 | hx1
  · have : Iic x ∩ Ico (0 : ℝ) 1 = Ico 0 1 :=
      inter_eq_right.2 fun y hy => hy.2.le.trans hx1
    rw [this, (prob_compl_eq_zero_iff measurableSet_Ico).1 hν,
      (prob_compl_eq_zero_iff measurableSet_Ico).1 hP]
  set A : ℕ → Set ℝ := fun n => {y | y ∈ Ico (0 : ℝ) 1 ∧ (y ≤ x ∨ digs b n y = digs b n x)} with hA
  have hAS : ∀ n, A n = {y | digs b n y ∈ digs b n '' A n} ∩ Ico 0 1 := by
    intro n
    ext y
    constructor
    · intro hy; exact ⟨⟨y, hy, rfl⟩, hy.1⟩
    · rintro ⟨⟨z, hz, hzy⟩, hy⟩
      refine ⟨hy, ?_⟩
      rcases hz.2 with h1 | h1
      · by_cases h2 : y ≤ x
        · exact Or.inl h2
        · right
          exact (digs_eq_of_between hb hz.1.1 h1 (not_le.1 h2).le hzy).symm
      · exact Or.inr (hzy.symm.trans h1)
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    rw [hAS]; exact (measurableSet_digs b n _).inter measurableSet_Ico
  have hAe : ∀ n, ν (A n) = P (A n) := by
    intro n
    have h1 : ∀ {ρ : Measure ℝ}, ρ (Ico (0 : ℝ) 1)ᶜ = 0 →
        ρ (A n) = ρ {y | digs b n y ∈ digs b n '' A n} := fun hρ => by
      conv_lhs => rw [hAS]
      exact measure_inter_conull' (measure_mono_null (fun x hx => hx.2) hρ)
    rw [h1 hν, h1 hP, measure_digs_eq hν hP hb h']
  have hanti : Antitone A := by
    refine antitone_nat_of_succ_le fun n y hy => ⟨hy.1, hy.2.imp_right fun h1 => ?_⟩
    have h2 := congrArg (List.take n) h1
    rwa [digs_add, digs_add, List.take_left' (length_digs _ _ _),
      List.take_left' (length_digs _ _ _)] at h2
  have hI : ⋂ n, A n = Iic x ∩ Ico 0 1 := by
    ext y
    simp only [mem_iInter, hA, mem_ofPred_eq, mem_inter_iff, mem_Iic]
    refine ⟨fun hy => ⟨?_, (hy 0).1⟩, fun hy n => ⟨hy.2, Or.inl hy.1⟩⟩
    by_contra hc
    have hyI := (hy 0).1
    have h1 : ∀ n, y - x ≤ (b⁻¹) ^ n := by
      intro n
      have h2 := (hy n).2.resolve_left hc
      have h3 := val_digs hb n hyI.1
      have h4 := val_digs hb n hx0
      rw [h2, h4] at h3
      have h5 := (iterate_mem_Ico (b := b) hyI n).2
      have h6 := (iterate_mem_Ico (b := b) ⟨hx0, hx1⟩ n).1
      have h7 : 0 < (b⁻¹) ^ n := by positivity
      nlinarith
    have h2 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := b⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hb)) h1
    linarith
  rw [← hI]
  have h1 := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hAm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hAm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  exact tendsto_nhds_unique (h1.congr hAe) h2

end BugeaudCantorSelfNormal
