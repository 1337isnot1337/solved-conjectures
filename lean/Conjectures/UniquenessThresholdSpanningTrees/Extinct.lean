import Conjectures.UniquenessThresholdSpanningTrees.Tree
import Mathlib.Probability.Independence.InfinitePi

/-!
# The branching process ends

The vertices of `Γ` have independent uniform labels. The bit of a vertex says whether its label is
less than `1/2`. The dependence relation `Dep` of the bits is a critical branching process, in which
each element has a first child with probability `1/2` and a second child with probability `1/2`. The
descendants of the two children are disjoint subsets of a free product. So the probability `sv n` of a
chain of length `n` satisfies `sv (n + 1) = sv n - sv n ^ 2 / 4`, and the process almost surely ends
(`ae_Ex'`).
-/

open MeasureTheory Set ProbabilityTheory
open MinimalSpanningForests (ltr)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

/-! ## The descendants -/

/-- The embedding of `C'` into `Γ`. -/
def kG : C →* G := gA.comp aZ

lemma kG_injective : Function.Injective kG := gA_injective.comp aZ_injective

/-- The set that contains the first child and its descendants for `u = gn⁻¹`, and the second child
and its descendants for `u = gn`. -/
def Ds (u : Z3) (f : G) : Set G :=
  {x | ∃ c, pt true c = gn ∧ pt false (ltr true gn⁻¹ * c) = u ∧ x = f * kG c}

lemma pt_other {t : Bool} {c : C} (h : pt t c ≠ 1) : pt (!t) c = 1 := by
  refine pt_of_idx ?_
  rw [idx_of_pt h]; cases t <;> decide

lemma ds_disjoint (f : G) : Disjoint (Ds gn⁻¹ f) (Ds gn f) := by
  rw [Set.disjoint_left]
  rintro x ⟨c, -, h1, rfl⟩ ⟨c', -, h2, h⟩
  rw [← kG_injective (mul_left_cancel h), h1] at h2
  exact absurd h2 (by decide)

lemma notMem_ds (u : Z3) (f : G) : f ∉ Ds u f := by
  rintro ⟨c, h1, -, h⟩
  have : c = 1 := kG_injective ((left_eq_mul.1 h).trans (map_one kG).symm)
  rw [this, pt_one] at h1
  exact absurd h1 (by decide)

lemma ds_step (c : C) (h1 : pt true c = 1 ∨ pt true c = gn) (h2 : pt false c = 1) :
    (pt true (ltr true gn * ltr false gn * ltr false gn * ltr true gn * c) = gn ∧
      pt false (ltr true gn⁻¹ * (ltr true gn * ltr false gn * ltr false gn * ltr true gn * c)) =
        gn⁻¹) ∧
    (pt true (ltr true gn * ltr false gn * c) = gn ∧
      pt false (ltr true gn⁻¹ * (ltr true gn * ltr false gn * c)) = gn) := by
  have e : ∀ x : C, ltr true gn⁻¹ * (ltr true gn * x) = x := fun x ↦ by
    rw [map_inv, inv_mul_cancel_left]
  have a1 : pt false (ltr true gn * c) = 1 := by
    refine pt_other (t := true) ?_
    rw [pt_ltr_mul]
    rcases h1 with h | h <;> rw [h] <;> decide
  have a2 : pt false (ltr false gn * (ltr false gn * (ltr true gn * c))) = gn⁻¹ := by
    rw [pt_ltr_mul, pt_ltr_mul, a1]; rfl
  have b2 : pt false (ltr false gn * c) = gn := by rw [pt_ltr_mul, h2]; rfl
  have a3 := pt_other (t := false) (c := ltr false gn * (ltr false gn * (ltr true gn * c)))
    (by rw [a2]; decide)
  have b3 := pt_other (t := false) (c := ltr false gn * c) (by rw [b2]; decide)
  rw [Bool.not_false] at a3 b3
  simp only [mul_assoc]
  rw [e, e, pt_ltr_mul true, pt_ltr_mul true, a3, b3]
  exact ⟨⟨rfl, a2⟩, rfl, b2⟩

lemma d1_eq (f : G) :
    d1 f = f * kG (ltr true gn * ltr false gn * ltr false gn * ltr true gn) := by
  simp only [d1, map_mul, ← mul_assoc]; rfl

lemma d2_eq (f : G) : d2 f = f * kG (ltr true gn * ltr false gn) := by
  simp only [d2, map_mul, ← mul_assoc]; rfl

lemma d1_mem (f : G) : d1 f ∈ Ds gn⁻¹ f := by
  have := (ds_step 1 (Or.inl (pt_one _)) (pt_one _)).1
  rw [mul_one] at this
  exact ⟨_, this.1, this.2, d1_eq f⟩

lemma d2_mem (f : G) : d2 f ∈ Ds gn f := by
  have := (ds_step 1 (Or.inl (pt_one _)) (pt_one _)).2
  rw [mul_one] at this
  exact ⟨_, this.1, this.2, d2_eq f⟩

/-- All proper descendants of `f`. -/
def De (f : G) : Set G := Ds gn⁻¹ f ∪ Ds gn f

lemma notMem_de (f : G) : f ∉ De f := fun h ↦ h.elim (notMem_ds _ f) (notMem_ds _ f)

lemma de_sub (f : G) : De (d1 f) ⊆ Ds gn⁻¹ f ∧ De (d2 f) ⊆ Ds gn f := by
  have key : ∀ {g x}, x ∈ De g → ∃ c, pt true c = gn ∧ x = g * kG c := by
    rintro g x (⟨c, h, -, h'⟩ | ⟨c, h, -, h'⟩) <;> exact ⟨c, h, h'⟩
  have h2 : ∀ {c : C}, pt true c = gn → pt false c = 1 := fun h ↦
    pt_other (t := true) (by rw [h]; decide)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, h, rfl⟩ := key hx
    have := (ds_step c (Or.inr h) (h2 h)).1
    exact ⟨_, this.1, this.2, by rw [d1_eq, map_mul kG _ c, mul_assoc]⟩
  · obtain ⟨c, h, rfl⟩ := key hx
    have := (ds_step c (Or.inr h) (h2 h)).2
    exact ⟨_, this.1, this.2, by rw [d2_eq, map_mul kG _ c, mul_assoc]⟩

/-! ## Labels -/

/-- The labels of the vertices. -/
abbrev Lb := G → unitInterval

/-- The law of independent uniform labels. -/
def lw : Measure Lb := Measure.infinitePi fun _ ↦ volume

instance : IsProbabilityMeasure lw := by unfold lw; infer_instance

/-- The bit of a vertex. -/
def bit (U : Lb) (x : G) : Bool := decide ((U x : ℝ) < 1 / 2)

/-- The σ-algebra of the labels in `S`. -/
@[instance_reducible] def Fm (S : Set G) : MeasurableSpace Lb :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun U : Lb ↦ U i) inferInstance

lemma Fm_le (S : Set G) : Fm S ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

lemma Fm_mono {S T : Set G} (h : S ⊆ T) : Fm S ≤ Fm T := biSup_mono fun _ hi ↦ h hi

lemma indep_Fm {S T : Set G} (h : Disjoint S T) : Indep (Fm S) (Fm T) lw :=
  indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
    (iIndepFun_infinitePi (P := fun _ : G ↦ (volume : Measure unitInterval))
      (X := fun _ u ↦ u) fun _ ↦ measurable_id) h

lemma measurable_label {S : Set G} {x : G} (h : x ∈ S) : Measurable[Fm S] fun U : Lb ↦ U x :=
  Measurable.mono (comap_measurable _) (le_biSup (fun i ↦
    MeasurableSpace.comap (fun U : Lb ↦ U i) inferInstance) h) le_rfl

lemma measurableSet_half : MeasurableSet {u : unitInterval | (u : ℝ) < 1 / 2} :=
  measurableSet_lt measurable_subtype_coe measurable_const

lemma measurableSet_bit {S : Set G} {x : G} (h : x ∈ S) (b : Bool) :
    MeasurableSet[Fm S] {U : Lb | bit U x = b} := by
  have h1 : MeasurableSet[Fm S] {U : Lb | (U x : ℝ) < 1 / 2} :=
    measurable_label h measurableSet_half
  cases b
  · convert h1.compl using 1
    ext U; simp [bit]
  · convert h1 using 1
    ext U; simp [bit]

lemma lw_bit (x : G) (b : Bool) : lw.real {U | bit U x = b} = 1 / 2 := by
  have h1 : lw.real {U : Lb | (U x : ℝ) < 1 / 2} = 1 / 2 := by
    have h := Measure.infinitePi_map_eval (fun _ : G ↦ (volume : Measure unitInterval)) x
    have h2 : lw {U : Lb | (U x : ℝ) < 1 / 2} = volume {u : unitInterval | (u : ℝ) < 1 / 2} := by
      rw [← h, Measure.map_apply (measurable_pi_apply x) measurableSet_half]; rfl
    have h3 : {u : unitInterval | (u : ℝ) < 1 / 2} = Iio ⟨1 / 2, by norm_num, by norm_num⟩ := rfl
    rw [measureReal_def, h2, h3, unitInterval.volume_Iio]
    norm_num
  cases b
  · have : {U : Lb | bit U x = false} = {U : Lb | (U x : ℝ) < 1 / 2}ᶜ := by ext U; simp [bit]
    have hm : MeasurableSet {U : Lb | (U x : ℝ) < 1 / 2} :=
      (measurable_pi_apply (X := fun _ : G ↦ unitInterval) x) measurableSet_half
    rw [this, probReal_compl_eq_one_sub hm, h1]
    norm_num
  · have : {U : Lb | bit U x = true} = {U : Lb | (U x : ℝ) < 1 / 2} := by ext U; simp [bit]
    rw [this, h1]

/-! ## Extinction -/

/-- There is a chain of `n` descendants. -/
def Sv (b : G → Bool) : ℕ → G → Prop
  | 0, _ => True
  | n + 1, f => (b (d1 f) = true ∧ Sv b n (d1 f)) ∨ (b (d2 f) = false ∧ Sv b n (d2 f))

lemma sv_of_not_acc {b : G → Bool} (n : ℕ) : ∀ f, ¬ Acc (Dep b) f → Sv b n f := by
  induction n with
  | zero => exact fun _ _ ↦ trivial
  | succ n ih =>
    intro f hf
    obtain ⟨h, h1, h2⟩ : ∃ h, Dep b h f ∧ ¬ Acc (Dep b) h := by
      by_contra hcon
      push Not at hcon
      exact hf ⟨f, hcon⟩
    rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact Or.inl ⟨h1, ih _ h2⟩
    · exact Or.inr ⟨h1, ih _ h2⟩

lemma measurableSet_Sv (n : ℕ) : ∀ f, MeasurableSet[Fm (De f)] {U : Lb | Sv (bit U) n f} := by
  induction n with
  | zero => intro f; exact MeasurableSet.univ
  | succ n ih =>
    intro f
    exact ((measurableSet_bit (Or.inl (d1_mem f)) true).inter
      (Fm_mono ((de_sub f).1.trans subset_union_left) _ (ih (d1 f)))).union
      ((measurableSet_bit (Or.inr (d2_mem f)) false).inter
        (Fm_mono ((de_sub f).2.trans subset_union_right) _ (ih (d2 f))))

/-- The probability of a chain of length `n`. -/
def sv : ℕ → ℝ
  | 0 => 1
  | n + 1 => sv n - sv n ^ 2 / 4

lemma lw_Sv (n : ℕ) : ∀ f, lw.real {U : Lb | Sv (bit U) n f} = sv n := by
  induction n with
  | zero => intro f; exact probReal_univ
  | succ n ih =>
    intro f
    have h1 : ∀ x b, lw.real ({U : Lb | bit U x = b} ∩ {U | Sv (bit U) n x}) = sv n / 2 := by
      intro x b
      have h := (Indep_iff _ _ _).1 (indep_Fm (Set.disjoint_singleton_left.2 (notMem_de x))) _ _
        (measurableSet_bit (mem_singleton x) b) (measurableSet_Sv n x)
      rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, lw_bit, ih]
      ring
    let E : Set Lb := {U : Lb | bit U (d1 f) = true} ∩ {U | Sv (bit U) n (d1 f)}
    let F : Set Lb := {U : Lb | bit U (d2 f) = false} ∩ {U | Sv (bit U) n (d2 f)}
    have mE : MeasurableSet[Fm (Ds gn⁻¹ f)] E :=
      (measurableSet_bit (d1_mem f) true).inter (Fm_mono (de_sub f).1 _ (measurableSet_Sv n _))
    have mF : MeasurableSet[Fm (Ds gn f)] F :=
      (measurableSet_bit (d2_mem f) false).inter (Fm_mono (de_sub f).2 _ (measurableSet_Sv n _))
    have h2 : lw.real (E ∩ F) = sv n / 2 * (sv n / 2) := by
      have h := (Indep_iff _ _ _).1 (indep_Fm (ds_disjoint f)) _ _ mE mF
      rw [measureReal_def, h, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, h1, h1]
    have h3 := measureReal_union_add_inter (μ := lw) (s := E) (Fm_le _ _ mF)
    have h4 : {U : Lb | Sv (bit U) (n + 1) f} = E ∪ F := rfl
    rw [h2, h1, h1] at h3
    rw [h4, sv]
    linarith

/-- The branching process almost surely ends. -/
theorem ae_Ex' : ∀ᵐ U ∂lw, Ex' (bit U) := by
  refine ae_all_iff.2 fun f ↦ ?_
  rw [ae_iff]
  by_contra hne
  have h1 : ∀ n, lw.real {U : Lb | ¬ Acc (Dep (bit U)) f} ≤ sv n := fun n ↦ by
    rw [← lw_Sv n f]
    exact measureReal_mono fun U hU ↦ sv_of_not_acc n f hU
  have h0 : 0 < lw.real {U : Lb | ¬ Acc (Dep (bit U)) f} :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  generalize lw.real {U : Lb | ¬ Acc (Dep (bit U)) f} = δ at h1 h0
  have h2 : ∀ n : ℕ, sv n ≤ 1 - n * (δ ^ 2 / 4) := fun n ↦ by
    induction n with
    | zero => simp [sv]
    | succ n ih =>
      have h3 := h1 n
      have h4 : δ ^ 2 ≤ sv n ^ 2 := pow_le_pow_left₀ h0.le h3 2
      rw [sv, Nat.cast_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ ^ 2 / 4))
  rw [div_lt_iff₀ (by positivity)] at hn
  have := (h1 n).trans (h2 n)
  linarith

end

end UniquenessThresholdSpanningTrees
