import Conjectures.LiftingsRespectCoordinates.Basic
import Mathlib.Order.PartialSups
import Mathlib.Probability.UniformOn

/-!
# Compatible lower densities on products of finite sets

Proposition 2 of the written proof. Let `L` be a well-ordered index set. Every product of finite
(or countable) discrete probability spaces over `L` whose points all have positive measure gets a
lower density by a recursion along the initial segments of `L`, and these densities are compatible
with all measure preserving maps that act on each coordinate separately.

The recursion `stage` acts on measurable sets that are literally determined by the coordinates
below the stage, so that no σ-algebras of sets modulo null sets are needed.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v w

variable {L : Type u} [LinearOrder L]

/-- The indices below a stage. The last stage is `⊤`. -/
def below (η : WithTop L) : Set L := {ξ | (ξ : WithTop L) < η}

/-- `ξ` is the largest index below `η`, so `η` is the successor of `ξ`. -/
def IsLast (η : WithTop L) (ξ : L) : Prop := (ξ : WithTop L) < η ∧ ∀ ξ' ∈ below η, ξ' ≤ ξ

/-- `s` is an increasing sequence below `η` that is strictly cofinal in `η`. -/
structure IsFundamental (η : WithTop L) (s : ℕ → L) : Prop where
  mono : Monotone s
  lt : ∀ k, (s k : WithTop L) < η
  cofinal : ∀ ξ ∈ below η, ∃ k, ξ < s k

lemma below_mono {η η' : WithTop L} (h : η ≤ η') : below η ⊆ below η' :=
  fun _ hξ => lt_of_lt_of_le hξ h

lemma below_top : below (⊤ : WithTop L) = univ := eq_univ_of_forall fun ξ => WithTop.coe_lt_top ξ

/-- If `η` has neither a predecessor nor a fundamental sequence, then every countable set of
indices below `η` is bounded below `η`. -/
lemma countable_bounded {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ)
    (h2 : ¬ ∃ s, IsFundamental η s) (hne : (below η).Nonempty) {M : Set L} (hM : M.Countable)
    (hMη : M ⊆ below η) : ∃ ξ : L, (ξ : WithTop L) < η ∧ M ⊆ below (ξ : WithTop L) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · exact ⟨ξ₀, hξ₀, empty_subset _⟩
  obtain ⟨m, rfl⟩ := hM.exists_eq_range hMne
  by_contra hcon
  push Not at hcon
  refine h2 ⟨partialSups m, (partialSups m).monotone, fun k => ?_, fun ξ hξ => ?_⟩
  · induction k with
    | zero => simpa [below] using hMη ⟨0, rfl⟩
    | succ k ih =>
      rw [← Order.succ_eq_add_one, partialSups_succ]
      rcases max_choice (partialSups m k) (m (Order.succ k)) with h | h
      · rw [h]; exact ih
      · rw [h]; exact hMη ⟨_, rfl⟩
  · have : ∃ ξ' ∈ below η, ξ < ξ' := by
      by_contra hc
      push Not at hc
      exact h1 ⟨ξ, hξ, hc⟩
    obtain ⟨ξ', hξ', hlt⟩ := this
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_subset.1 (hcon ξ' hξ')
    refine ⟨k, hlt.trans_le (le_trans ?_ (le_partialSups m k))⟩
    simpa [below] using hk

section Def

variable {K : L → Type v} [∀ ξ, MeasurableSpace (K ξ)] (ν : ∀ ξ, Measure (K ξ))

/-- The recursion for the lower densities. At a successor stage the last coordinate is fixed. At a
stage with a fundamental sequence, `E` has density one along the averages over the coordinates of
the sequence. At all other stages the earlier values are collected. -/
noncomputable def stage [WellFoundedLT L] (η : WithTop L) (E : Set (∀ ξ, K ξ)) : Set (∀ ξ, K ξ) :=
  open Classical in
  if h : ∃ ξ, IsLast η ξ then
    {x | x ∈ stage (h.choose : WithTop L) {y | update y h.choose (x h.choose) ∈ E}}
  else if h : ∃ s, IsFundamental η s then
    {x | ∀ q : ℚ, q < 1 → ∃ n, ∀ k ≥ n,
      x ∈ stage (h.choose k : WithTop L)
        {y | (q : ℝ) < avg ν (below (h.choose k : WithTop L)) E y}}
  else {x | E = univ ∨ ∃ ξ : L, ∃ _ : (ξ : WithTop L) < η,
    DeterminedBy (below (ξ : WithTop L)) E ∧ x ∈ stage (ξ : WithTop L) E}
termination_by WellFounded.wrap (wellFounded_lt (α := WithTop L)) η
decreasing_by
  · exact h.choose_spec.1
  · exact h.choose_spec.lt k
  · assumption

lemma IsLast.unique {η : WithTop L} {ξ ξ' : L} (h : IsLast η ξ) (h' : IsLast η ξ') : ξ = ξ' :=
  le_antisymm (h'.2 _ h.1) (h.2 _ h'.1)

lemma mem_stage_last [WellFoundedLT L] {η : WithTop L} {ξ : L} (h : IsLast η ξ) (E : Set (∀ ξ, K ξ))
    (x : ∀ ξ, K ξ) :
    x ∈ stage ν η E ↔ x ∈ stage ν (ξ : WithTop L) {y | update y ξ (x ξ) ∈ E} := by
  have h' : ∃ ξ, IsLast η ξ := ⟨ξ, h⟩
  have : h'.choose = ξ := h'.choose_spec.unique h
  rw [stage.eq_def ν η E]
  rw [dite_eq_left h', mem_ofPred_eq, this]

/-- The fundamental sequence that is used at the stage `η`. -/
noncomputable def fundSeq {η : WithTop L} (h : ∃ s, IsFundamental η s) : ℕ → L := h.choose

lemma fundSeq_spec {η : WithTop L} (h : ∃ s, IsFundamental η s) :
    IsFundamental η (fundSeq h) := h.choose_spec

lemma not_last_of_fundamental {η : WithTop L} (h : ∃ s, IsFundamental η s) :
    ¬ ∃ ξ, IsLast η ξ := by
  rintro ⟨ξ, hξ⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨k, hk⟩ := hs.cofinal ξ hξ.1
  exact absurd (hξ.2 _ (hs.lt k)) (not_le.2 hk)

lemma mem_stage_fund [WellFoundedLT L] {η : WithTop L} (h : ∃ s, IsFundamental η s) (E : Set (∀ ξ, K ξ))
    (x : ∀ ξ, K ξ) :
    x ∈ stage ν η E ↔ ∀ q : ℚ, q < 1 → ∃ n, ∀ k ≥ n, x ∈ stage ν ((fundSeq h k : L) : WithTop L)
      {y | (q : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E y} := by
  rw [stage.eq_def ν η E]
  rw [dite_eq_right (not_last_of_fundamental h), dite_eq_left h]
  rfl

lemma mem_stage_other [WellFoundedLT L] {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ) (h2 : ¬ ∃ s, IsFundamental η s)
    (E : Set (∀ ξ, K ξ)) (x : ∀ ξ, K ξ) :
    x ∈ stage ν η E ↔ E = univ ∨ ∃ ξ : L, (ξ : WithTop L) < η ∧
      DeterminedBy (below (ξ : WithTop L)) E ∧ x ∈ stage ν (ξ : WithTop L) E := by
  rw [stage.eq_def ν η E]
  rw [dite_eq_right h1, dite_eq_right h2]
  simp only [mem_ofPred_eq, exists_prop]

end Def

variable [WellFoundedLT L]

section Good

variable {K : L → Type v} [∀ ξ, MeasurableSpace (K ξ)] (ν : ∀ ξ, Measure (K ξ))

/-- The induction hypothesis: `stage ν η` is a lower density on the measurable sets that are
determined by coordinates below `η`, and it extends the earlier stages. -/
structure Good (η : WithTop L) : Prop where
  mono : ∀ E F, MeasurableSet E → MeasurableSet F → DeterminedBy (below η) E →
    DeterminedBy (below η) F → (∀ᵐ x ∂Measure.infinitePi ν, x ∈ E → x ∈ F) →
    stage ν η E ⊆ stage ν η F
  inter : ∀ E F, MeasurableSet E → MeasurableSet F → DeterminedBy (below η) E →
    DeterminedBy (below η) F → stage ν η E ∩ stage ν η F ⊆ stage ν η (E ∩ F)
  empty : stage ν η ∅ = ∅
  univ : stage ν η univ = univ
  ae : ∀ E, MeasurableSet E → DeterminedBy (below η) E →
    ∀ᵐ x ∂Measure.infinitePi ν, x ∈ stage ν η E ↔ x ∈ E
  ext : ∀ ξ : L, (ξ : WithTop L) < η → ∀ E, MeasurableSet E →
    DeterminedBy (below (ξ : WithTop L)) E → stage ν η E = stage ν (ξ : WithTop L) E

variable [∀ ξ, IsProbabilityMeasure (ν ξ)]

omit [WellFoundedLT L] in
/-- A property that holds almost everywhere still holds almost everywhere if one coordinate is
fixed to a value of positive measure. -/
lemma ae_update {ξ : L} {a : K ξ} [MeasurableSingletonClass (K ξ)] (ha : ν ξ {a} ≠ 0)
    {p : (∀ ξ, K ξ) → Prop} (h : ∀ᵐ x ∂Measure.infinitePi ν, p x) :
    ∀ᵐ x ∂Measure.infinitePi ν, p (update x ξ a) := by
  have h1 := (measurePreserving_mix ν {ξ}ᶜ).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  have hf : ∃ᵐ y ∂Measure.infinitePi ν, y ξ = a := by
    rw [frequently_ae_iff]
    have := (measurePreserving_eval_infinitePi ν ξ).measure_preimage
      (measurableSet_singleton a).nullMeasurableSet
    change Measure.infinitePi ν (eval ξ ⁻¹' {a}) ≠ 0
    rwa [this]
  obtain ⟨y, hy, hya⟩ := (hf.and_eventually hx).exists
  convert hya
  funext ζ
  by_cases hζ : ζ = ξ
  · subst hζ
    rw [update_self, mix_of_notMem (by simp), hy]
  · rw [update_of_ne hζ, mix_of_mem (by simpa using hζ)]

omit [WellFoundedLT L] [∀ ξ, MeasurableSpace (K ξ)] in
lemma DeterminedBy.update_section {η : WithTop L} {ξ : L} (h : IsLast η ξ)
    {E : Set (∀ ξ, K ξ)} (hE : DeterminedBy (below η) E) (a : K ξ) :
    DeterminedBy (below (ξ : WithTop L)) {y | update y ξ a ∈ E} := by
  intro y hy y' hyy'
  refine hE hy _ fun ζ hζ => ?_
  by_cases hc : ζ = ξ
  · subst hc; simp
  · rw [update_of_ne hc, update_of_ne hc]
    exact hyy' ζ (WithTop.coe_lt_coe.2 (lt_of_le_of_ne (h.2 ζ hζ) hc))

omit [WellFoundedLT L] in
lemma measurableSet_update {ξ : L} (a : K ξ) {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E) :
    MeasurableSet {y | update y ξ a ∈ E} := by
  have : Measurable fun y : ∀ ξ, K ξ => update y ξ a := by fun_prop
  exact this hE

lemma good_last [∀ ξ, Countable (K ξ)] [∀ ξ, MeasurableSingletonClass (K ξ)]
    (hpos : ∀ ξ a, ν ξ {a} ≠ 0) {η : WithTop L} {ξ : L} (h : IsLast η ξ)
    (ih : Good ν (ξ : WithTop L)) : Good ν η where
  mono E F hE hF hE' hF' hEF x hx := by
    rw [mem_stage_last ν h] at hx ⊢
    exact ih.mono _ _ (measurableSet_update _ hE) (measurableSet_update _ hF)
      (hE'.update_section h _) (hF'.update_section h _) (ae_update ν (hpos _ _) hEF) hx
  inter E F hE hF hE' hF' x hx := by
    obtain ⟨h1, h2⟩ := hx
    rw [mem_stage_last ν h] at h1 h2 ⊢
    exact ih.inter _ _ (measurableSet_update _ hE) (measurableSet_update _ hF)
      (hE'.update_section h _) (hF'.update_section h _) ⟨h1, h2⟩
  empty := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_stage_last ν h] at hx
    have h0 := ih.empty
    simp only [mem_empty_iff_false, ofPred_false] at hx
    rw [h0] at hx
    exact hx
  univ := by
    refine eq_univ_of_forall fun x => ?_
    rw [mem_stage_last ν h]
    simp only [mem_univ, ofPred_true, ih.univ]
  ae E hE hE' := by
    have : ∀ᵐ x ∂Measure.infinitePi ν, ∀ a : K ξ,
        x ∈ stage ν (ξ : WithTop L) {y | update y ξ a ∈ E} ↔ update x ξ a ∈ E :=
      ae_all_iff.2 fun a => ih.ae _ (measurableSet_update _ hE) (hE'.update_section h a)
    filter_upwards [this] with x hx
    rw [mem_stage_last ν h, hx, update_eq_self]
  ext ξ' hξ' E hE hE' := by
    have hle : ξ' ≤ ξ := h.2 _ hξ'
    have hu : ∀ a : K ξ, {y | update y ξ a ∈ E} = E := fun a => by
      ext y
      refine hE'.mem_iff fun ζ hζ => update_of_ne ?_ _ _
      exact ((WithTop.coe_lt_coe.1 hζ).trans_le hle).ne
    have h1 : stage ν η E = stage ν (ξ : WithTop L) E := by
      ext x
      rw [mem_stage_last ν h, hu]
    rw [h1]
    rcases hle.eq_or_lt with rfl | hlt
    · rfl
    · exact ih.ext ξ' (WithTop.coe_lt_coe.2 hlt) E hE hE'

omit [LinearOrder L] [WellFoundedLT L] in
lemma measurableSet_avg_gt (A : Set L) {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E) (q : ℚ) :
    MeasurableSet {y | (q : ℝ) < avg ν A E y} :=
  measurableSet_lt measurable_const (measurable_avg ν A hE)

omit [LinearOrder L] [WellFoundedLT L] [∀ ξ, IsProbabilityMeasure (ν ξ)] in
lemma determinedBy_avg_gt (A : Set L) (E : Set (∀ ξ, K ξ)) (q : ℚ) :
    DeterminedBy A {y | (q : ℝ) < avg ν A E y} := by
  intro y hy y' h
  simpa only [mem_ofPred_eq, avg_congr ν A E h] using hy

lemma good_fund {η : WithTop L} (h : ∃ s, IsFundamental η s)
    (ih : ∀ ξ : L, (ξ : WithTop L) < η → Good ν (ξ : WithTop L)) : Good ν η where
  mono E F hE hF _ _ hEF x hx := by
    rw [mem_stage_fund ν h] at hx ⊢
    intro q hq
    obtain ⟨n, hn⟩ := hx q hq
    refine ⟨n, fun k hk => (ih _ ((fundSeq_spec h).lt k)).mono _ _ (measurableSet_avg_gt ν _ hE q)
      (measurableSet_avg_gt ν _ hF q) (determinedBy_avg_gt ν _ E q) (determinedBy_avg_gt ν _ F q)
      ?_ (hn k hk)⟩
    filter_upwards [avg_mono_ae ν (below ((fundSeq h k : L) : WithTop L)) hEF] with y hy h1
    exact lt_of_lt_of_le h1 hy
  inter E F hE hF _ _ x hx := by
    obtain ⟨h1, h2⟩ := hx
    rw [mem_stage_fund ν h] at h1 h2 ⊢
    intro q hq
    have hq' : (1 + q) / 2 < 1 := by linarith
    obtain ⟨n₁, hn₁⟩ := h1 _ hq'
    obtain ⟨n₂, hn₂⟩ := h2 _ hq'
    refine ⟨max n₁ n₂, fun k hk => ?_⟩
    have g := ih _ ((fundSeq_spec h).lt k)
    have mE := measurableSet_avg_gt ν (below ((fundSeq h k : L) : WithTop L)) hE ((1 + q) / 2)
    have mF := measurableSet_avg_gt ν (below ((fundSeq h k : L) : WithTop L)) hF ((1 + q) / 2)
    have dE := determinedBy_avg_gt ν (below ((fundSeq h k : L) : WithTop L)) E ((1 + q) / 2)
    have dF := determinedBy_avg_gt ν (below ((fundSeq h k : L) : WithTop L)) F ((1 + q) / 2)
    refine g.mono _ _ (mE.inter mF) (measurableSet_avg_gt ν _ (hE.inter hF) q) (dE.inter dF)
      (determinedBy_avg_gt ν _ _ q) (ae_of_all _ fun y hy => ?_)
      (g.inter _ _ mE mF dE dF ⟨hn₁ k ((le_max_left _ _).trans hk),
        hn₂ k ((le_max_right _ _).trans hk)⟩)
    have h3 := avg_inter_ge ν (below ((fundSeq h k : L) : WithTop L)) (E := E) hF y
    have h4 : (((1 + q) / 2 : ℚ) : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E y := hy.1
    have h5 : (((1 + q) / 2 : ℚ) : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) F y := hy.2
    push_cast at h4 h5
    change (q : ℝ) < _
    linarith
  empty := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_stage_fund ν h] at hx
    obtain ⟨n, hn⟩ := hx 0 (by norm_num)
    have := hn n le_rfl
    simp only [avg_empty, Rat.cast_zero, lt_irrefl, ofPred_false,
      (ih _ ((fundSeq_spec h).lt n)).empty] at this
    exact this
  univ := by
    refine eq_univ_of_forall fun x => ?_
    rw [mem_stage_fund ν h]
    refine fun q hq => ⟨0, fun k _ => ?_⟩
    have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
    simp only [avg_univ, hq', ofPred_true, (ih _ ((fundSeq_spec h).lt k)).univ, mem_univ]
  ae E hE hE' := by
    have hs := fundSeq_spec h
    have hu : DeterminedBy (⋃ k, below ((fundSeq h k : L) : WithTop L)) E := by
      refine hE'.mono fun ξ hξ => ?_
      obtain ⟨k, hk⟩ := hs.cofinal ξ hξ
      exact mem_iUnion.2 ⟨k, WithTop.coe_lt_coe.2 hk⟩
    have h1 : ∀ᵐ x ∂Measure.infinitePi ν, ∀ (k : ℕ) (q : ℚ),
        x ∈ stage ν ((fundSeq h k : L) : WithTop L)
          {y | (q : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E y} ↔
        (q : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E x :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun q => (ih _ (hs.lt k)).ae _
        (measurableSet_avg_gt ν _ hE q) (determinedBy_avg_gt ν _ E q)
    filter_upwards [h1, tendsto_avg ν
      (fun i j hij => below_mono (WithTop.coe_le_coe.2 (hs.mono hij))) hE hu] with x hx hlim
    rw [mem_stage_fund ν h]
    simp only [hx]
    constructor
    · intro H
      by_contra hxE
      rw [indicator_of_notMem hxE] at hlim
      obtain ⟨n, hn⟩ := H (1 / 2) (by norm_num)
      obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually_lt_const (u := 1 / 2) (by norm_num))
      have h1 := hn _ (le_max_left n m)
      have h2 := hm _ (le_max_right n m)
      push_cast at h1
      linarith
    · intro hxE q hq
      rw [indicator_of_mem hxE] at hlim
      exact eventually_atTop.1 (hlim.eventually_const_lt (by exact_mod_cast hq))
  ext ξ hξ E hE hE' := by
    have hs := fundSeq_spec h
    obtain ⟨k₀, hk₀⟩ := hs.cofinal ξ hξ
    have hlt : ∀ k ≥ k₀, ξ < fundSeq h k := fun k hk => hk₀.trans_le (hs.mono hk)
    have hav : ∀ k ≥ k₀, ∀ y, avg ν (below ((fundSeq h k : L) : WithTop L)) E y =
        E.indicator (fun _ => 1) y := fun k hk y =>
      avg_of_determinedBy ν (hE'.mono (below_mono (WithTop.coe_le_coe.2 (hlt k hk).le))) y
    have hst : ∀ k ≥ k₀, stage ν ((fundSeq h k : L) : WithTop L) E = stage ν (ξ : WithTop L) E :=
      fun k hk => (ih _ (hs.lt k)).ext ξ (WithTop.coe_lt_coe.2 (hlt k hk)) E hE hE'
    ext x
    rw [mem_stage_fund ν h]
    constructor
    · intro H
      obtain ⟨n, hn⟩ := H (1 / 2) (by norm_num)
      have h1 := hn _ (le_max_left n k₀)
      have h2 : {y | ((1 / 2 : ℚ) : ℝ) <
          avg ν (below ((fundSeq h (max n k₀) : L) : WithTop L)) E y} = E := by
        ext y
        rw [mem_ofPred_eq, hav _ (le_max_right n k₀)]
        by_cases hy : y ∈ E
        · simp only [indicator_of_mem hy, hy, iff_true]; norm_num
        · simp only [indicator_of_notMem hy, hy, iff_false]; norm_num
      rwa [h2, hst _ (le_max_right n k₀)] at h1
    · intro hx q hq
      have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
      refine ⟨k₀, fun k hk => ?_⟩
      rw [← hst k hk] at hx
      by_cases h0 : (0 : ℝ) ≤ q
      · have h2 : {y | (q : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E y} = E := by
          ext y
          rw [mem_ofPred_eq, hav k hk]
          by_cases hy : y ∈ E
          · simp only [indicator_of_mem hy, hy, hq']
          · simp only [indicator_of_notMem hy, hy, iff_false, not_lt, h0]
        rwa [h2]
      · have h2 : {y | (q : ℝ) < avg ν (below ((fundSeq h k : L) : WithTop L)) E y} = univ :=
          eq_univ_of_forall fun y => (not_le.1 h0).trans_le (avg_nonneg ν _ E y)
        rw [h2, (ih _ (hs.lt k)).univ]
        trivial

omit [∀ ξ, IsProbabilityMeasure (ν ξ)] [WellFoundedLT L] in
/-- At a stage without a predecessor and without a fundamental sequence, every measurable set is
determined by the coordinates below an earlier stage. -/
lemma exists_earlier {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ) (h2 : ¬ ∃ s, IsFundamental η s)
    (hne : (below η).Nonempty) {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E)
    (hE' : DeterminedBy (below η) E) :
    ∃ ξ : L, (ξ : WithTop L) < η ∧ DeterminedBy (below (ξ : WithTop L)) E := by
  obtain ⟨M, hM, hEM⟩ := exists_countable_determinedBy hE
  obtain ⟨ξ, hξ, hMξ⟩ := countable_bounded h1 h2 hne (hM.mono (inter_subset_left (t := below η)))
    inter_subset_right
  exact ⟨ξ, hξ, (hEM.inter_index hE').mono hMξ⟩

omit [∀ ξ, IsProbabilityMeasure (ν ξ)] in
lemma stage_other_ext {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ) (h2 : ¬ ∃ s, IsFundamental η s)
    (ih : ∀ ξ : L, (ξ : WithTop L) < η → Good ν (ξ : WithTop L)) {ξ : L}
    (hξ : (ξ : WithTop L) < η) {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E)
    (hE' : DeterminedBy (below (ξ : WithTop L)) E) :
    stage ν η E = stage ν (ξ : WithTop L) E := by
  ext x
  rw [mem_stage_other ν h1 h2]
  refine ⟨?_, fun hx => Or.inr ⟨ξ, hξ, hE', hx⟩⟩
  rintro (rfl | ⟨ξ', hξ', hd, hx⟩)
  · rw [(ih ξ hξ).univ]; trivial
  · rcases lt_trichotomy ξ ξ' with hlt | rfl | hlt
    · rwa [(ih ξ' hξ').ext ξ (WithTop.coe_lt_coe.2 hlt) E hE hE'] at hx
    · exact hx
    · rwa [(ih ξ hξ).ext ξ' (WithTop.coe_lt_coe.2 hlt) E hE hd]

omit [∀ ξ, IsProbabilityMeasure (ν ξ)] in
lemma stage_other_zero {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ) (h2 : ¬ ∃ s, IsFundamental η s)
    (h0 : below η = ∅) {E : Set (∀ ξ, K ξ)} (hE' : DeterminedBy (below η) E) :
    stage ν η E = E := by
  ext x
  rw [mem_stage_other ν h1 h2]
  have hno : ¬ ∃ ξ : L, (ξ : WithTop L) < η ∧ DeterminedBy (below (ξ : WithTop L)) E ∧
      x ∈ stage ν (ξ : WithTop L) E := by
    rintro ⟨ξ, hξ, -⟩
    have : ξ ∈ below η := hξ
    rw [h0] at this
    exact this
  rw [h0] at hE'
  rcases determinedBy_empty_iff hE' with rfl | rfl
  · simp only [hno, or_false, mem_empty_iff_false, iff_false]
    intro h
    have : x ∈ (∅ : Set (∀ ξ, K ξ)) := h ▸ mem_univ x
    exact this
  · simp

lemma good_other {η : WithTop L} (h1 : ¬ ∃ ξ, IsLast η ξ) (h2 : ¬ ∃ s, IsFundamental η s)
    (ih : ∀ ξ : L, (ξ : WithTop L) < η → Good ν (ξ : WithTop L)) : Good ν η := by
  rcases (below η).eq_empty_or_nonempty with h0 | hne
  · have hz := fun {E : Set (∀ ξ, K ξ)} (hE : DeterminedBy (below η) E) =>
      stage_other_zero ν h1 h2 h0 hE
    refine ⟨fun E F hE hF hE' hF' hEF => ?_, fun E F _ _ hE' hF' => ?_, hz fun _ h => h.elim,
      hz fun _ _ _ _ => trivial, fun E _ hE' => ae_of_all _ fun x => by rw [hz hE'],
      fun ξ hξ => ?_⟩
    · rw [hz hE', hz hF']
      rw [h0] at hE' hF'
      rcases determinedBy_empty_iff hF' with rfl | rfl
      · rcases determinedBy_empty_iff hE' with rfl | rfl
        · exact Subset.rfl
        · obtain ⟨x, hx⟩ := hEF.exists
          exact (hx trivial).elim
      · exact subset_univ _
    · rw [hz hE', hz hF', hz (hE'.inter hF')]
    · have : ξ ∈ below η := hξ
      rw [h0] at this
      exact this.elim
  · have hx := fun {ξ : L} (hξ : (ξ : WithTop L) < η) {E : Set (∀ ξ, K ξ)}
      (hE : MeasurableSet E) (hE' : DeterminedBy (below (ξ : WithTop L)) E) =>
      stage_other_ext ν h1 h2 ih hξ hE hE'
    have hcommon : ∀ E F : Set (∀ ξ, K ξ), MeasurableSet E → MeasurableSet F →
        DeterminedBy (below η) E → DeterminedBy (below η) F → ∃ ξ : L, (ξ : WithTop L) < η ∧
          DeterminedBy (below (ξ : WithTop L)) E ∧ DeterminedBy (below (ξ : WithTop L)) F := by
      intro E F hE hF hE' hF'
      obtain ⟨ξ, hξ, h3⟩ := exists_earlier h1 h2 hne hE hE'
      obtain ⟨ζ, hζ, h4⟩ := exists_earlier h1 h2 hne hF hF'
      rcases le_total ξ ζ with h | h
      · exact ⟨ζ, hζ, h3.mono (below_mono (WithTop.coe_le_coe.2 h)), h4⟩
      · exact ⟨ξ, hξ, h3, h4.mono (below_mono (WithTop.coe_le_coe.2 h))⟩
    obtain ⟨ξ₀, hξ₀⟩ := hne
    refine ⟨fun E F hE hF hE' hF' hEF => ?_, fun E F hE hF hE' hF' => ?_, ?_, ?_,
      fun E hE hE' => ?_, fun ξ hξ E hE hE' => hx hξ hE hE'⟩
    · obtain ⟨ξ, hξ, h3, h4⟩ := hcommon E F hE hF hE' hF'
      rw [hx hξ hE h3, hx hξ hF h4]
      exact (ih ξ hξ).mono E F hE hF h3 h4 hEF
    · obtain ⟨ξ, hξ, h3, h4⟩ := hcommon E F hE hF hE' hF'
      rw [hx hξ hE h3, hx hξ hF h4, hx hξ (hE.inter hF) (h3.inter h4)]
      exact (ih ξ hξ).inter E F hE hF h3 h4
    · rw [hx hξ₀ .empty fun _ h => h.elim, (ih ξ₀ hξ₀).empty]
    · rw [hx hξ₀ .univ fun _ _ _ _ => trivial, (ih ξ₀ hξ₀).univ]
    · obtain ⟨ξ, hξ, h3, -⟩ := hcommon E E hE hE hE' hE'
      rw [hx hξ hE h3]
      exact (ih ξ hξ).ae E hE h3

variable [∀ ξ, Countable (K ξ)] [∀ ξ, MeasurableSingletonClass (K ξ)]

theorem good (hpos : ∀ ξ a, ν ξ {a} ≠ 0) (η : WithTop L) : Good ν η := by
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    by_cases h1 : ∃ ξ, IsLast η ξ
    · obtain ⟨ξ, hξ⟩ := h1
      exact good_last ν hpos hξ (ih _ hξ.1)
    by_cases h2 : ∃ s, IsFundamental η s
    · exact good_fund ν h2 fun ξ hξ => ih _ hξ
    · exact good_other ν h1 h2 fun ξ hξ => ih _ hξ

end Good

section Naturality

variable {K : L → Type v} [∀ ξ, MeasurableSpace (K ξ)] (ν : ∀ ξ, Measure (K ξ))
  [∀ ξ, IsProbabilityMeasure (ν ξ)]
  {K' : L → Type w} [∀ ξ, MeasurableSpace (K' ξ)] (ν' : ∀ ξ, Measure (K' ξ))
  [∀ ξ, IsProbabilityMeasure (ν' ξ)] {π : ∀ ξ, K' ξ → K ξ}

/-- The map between products that acts on every coordinate separately. -/
def coordMap (π : ∀ ξ, K' ξ → K ξ) (x : ∀ ξ, K' ξ) : ∀ ξ, K ξ := fun ξ => π ξ (x ξ)

omit [LinearOrder L] [WellFoundedLT L] [∀ ξ, IsProbabilityMeasure (ν ξ)] in
lemma measurePreserving_coordMap (hπ : ∀ ξ, MeasurePreserving (π ξ) (ν' ξ) (ν ξ)) :
    MeasurePreserving (coordMap π) (Measure.infinitePi ν') (Measure.infinitePi ν) := by
  have h1 : ∀ ξ, Measurable (π ξ) := fun ξ => (hπ ξ).measurable
  refine ⟨by unfold coordMap; fun_prop, ?_⟩
  have := Measure.infinitePi_map_pi (μ := ν') h1
  simp only [(hπ _).map_eq] at this
  exact this

omit [LinearOrder L] [WellFoundedLT L] [∀ ξ, IsProbabilityMeasure (ν ξ)] in
lemma avg_coordMap (hπ : ∀ ξ, MeasurePreserving (π ξ) (ν' ξ) (ν ξ)) (A : Set L)
    {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E) (x : ∀ ξ, K' ξ) :
    avg ν' A (coordMap π ⁻¹' E) x = avg ν A E (coordMap π x) := by
  have h := (measurePreserving_coordMap ν ν' hπ).measure_preimage
    (measurable_mix_right A (coordMap π x) hE).nullMeasurableSet
  simp only [avg, Measure.real]
  congr 1
  refine Eq.trans ?_ h
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq]
  have : coordMap π (mix A x y) = mix A (coordMap π x) (coordMap π y) := by
    funext i
    by_cases hi : i ∈ A <;> simp [coordMap, mix, hi]
  rw [this]

theorem stage_coordMap [∀ ξ, Countable (K ξ)] [∀ ξ, MeasurableSingletonClass (K ξ)]
    [∀ ξ, Countable (K' ξ)] [∀ ξ, MeasurableSingletonClass (K' ξ)]
    (hpos : ∀ ξ a, ν ξ {a} ≠ 0) (hpos' : ∀ ξ a, ν' ξ {a} ≠ 0)
    (hπ : ∀ ξ, MeasurePreserving (π ξ) (ν' ξ) (ν ξ)) (η : WithTop L)
    {E : Set (∀ ξ, K ξ)} (hE : MeasurableSet E) (hE' : DeterminedBy (below η) E) :
    stage ν' η (coordMap π ⁻¹' E) = coordMap π ⁻¹' stage ν η E := by
  have hm := (measurePreserving_coordMap ν ν' hπ).measurable
  have hdet : ∀ {A : Set L} {E : Set (∀ ξ, K ξ)}, DeterminedBy A E →
      DeterminedBy A (coordMap π ⁻¹' E) := fun h x hx x' hxx' =>
    h hx _ fun i hi => by simp only [coordMap, hxx' i hi]
  induction η using WellFoundedLT.induction generalizing E with
  | ind η ih =>
    by_cases h1 : ∃ ξ, IsLast η ξ
    · obtain ⟨ξ, hξ⟩ := h1
      ext x
      rw [mem_preimage, mem_stage_last ν' hξ, mem_stage_last ν hξ, ← mem_preimage,
        ← ih _ hξ.1 (measurableSet_update _ hE) (hE'.update_section hξ _)]
      have : {y | update y ξ (x ξ) ∈ coordMap π ⁻¹' E} =
          coordMap π ⁻¹' {y | update y ξ (coordMap π x ξ) ∈ E} := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq]
        have : coordMap π (update y ξ (x ξ)) = update (coordMap π y) ξ (coordMap π x ξ) := by
          funext ζ
          by_cases hζ : ζ = ξ
          · subst hζ; simp [coordMap]
          · simp [coordMap, update_of_ne hζ]
        rw [this]
      rw [this]
    by_cases h2 : ∃ s, IsFundamental η s
    · ext x
      rw [mem_preimage, mem_stage_fund ν' h2, mem_stage_fund ν h2]
      refine forall₂_congr fun q _ => exists_congr fun n => forall₂_congr fun k _ => ?_
      rw [← mem_preimage, ← ih _ ((fundSeq_spec h2).lt k) (measurableSet_avg_gt ν _ hE q)
        (determinedBy_avg_gt ν _ E q)]
      simp only [avg_coordMap ν ν' hπ _ hE]
      rfl
    · rcases (below η).eq_empty_or_nonempty with h0 | hne
      · rw [stage_other_zero ν h1 h2 h0 hE', stage_other_zero ν' h1 h2 h0 (hdet hE')]
      · obtain ⟨ξ, hξ, h3⟩ := exists_earlier h1 h2 hne hE hE'
        rw [stage_other_ext ν h1 h2 (fun ξ _ => good ν hpos _) hξ hE h3,
          stage_other_ext ν' h1 h2 (fun ξ _ => good ν' hpos' _) hξ (hm hE) (hdet h3)]
        exact ih _ hξ hE h3

end Naturality

section Density

variable {K : L → Type v} [∀ ξ, MeasurableSpace (K ξ)] (ν : ∀ ξ, Measure (K ξ))

/-- The compatible lower density `Φ`: the last stage of the recursion, applied to a measurable set
that differs from `E` by a null set. -/
noncomputable def compatDensity (E : Set (∀ ξ, K ξ)) : Set (∀ ξ, K ξ) :=
  stage ν ⊤ (toMeasurable (Measure.infinitePi ν) E)

variable [∀ ξ, IsProbabilityMeasure (ν ξ)]
  [∀ ξ, Countable (K ξ)] [∀ ξ, MeasurableSingletonClass (K ξ)]

omit [∀ ξ, IsProbabilityMeasure (ν ξ)] [∀ ξ, Countable (K ξ)] [WellFoundedLT L]
  [∀ ξ, MeasurableSingletonClass (K ξ)] [∀ ξ, MeasurableSpace (K ξ)] in
lemma determinedBy_below_top (E : Set (∀ ξ, K ξ)) : DeterminedBy (below (⊤ : WithTop L)) E := by
  rw [below_top]; exact determinedBy_univ E

lemma stage_top_congr (hpos : ∀ ξ a, ν ξ {a} ≠ 0) {E F : Set (∀ ξ, K ξ)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[Measure.infinitePi ν] F) :
    stage ν ⊤ E = stage ν ⊤ F :=
  subset_antisymm
    ((good ν hpos ⊤).mono E F hE hF (determinedBy_below_top E) (determinedBy_below_top F)
      (h.mem_iff.mono fun _ hx => hx.1))
    ((good ν hpos ⊤).mono F E hF hE (determinedBy_below_top F) (determinedBy_below_top E)
      (h.mem_iff.mono fun _ hx => hx.2))

/-- The recursion gives a lower density. -/
theorem isLowerDensity_compatDensity (hpos : ∀ ξ a, ν ξ {a} ≠ 0) :
    IsLowerDensity (Measure.infinitePi ν) (compatDensity ν) := by
  have hm := fun E : Set (∀ ξ, K ξ) => measurableSet_toMeasurable (Measure.infinitePi ν) E
  have ht := fun {E : Set (∀ ξ, K ξ)} (hE : NullMeasurableSet E (Measure.infinitePi ν)) =>
    hE.toMeasurable_ae_eq
  have g := good ν hpos ⊤
  have hz : ∀ {E F : Set (∀ ξ, K ξ)}, MeasurableSet F → NullMeasurableSet E (Measure.infinitePi ν) →
      E =ᵐ[Measure.infinitePi ν] F → compatDensity ν E = stage ν ⊤ F := fun hF hE h =>
    stage_top_congr ν hpos (hm _) hF ((ht hE).trans h)
  refine ⟨?_, ?_, fun E F hE hF => ?_, fun E F hE hF h => ?_, fun E hE => ?_⟩
  · rw [hz .empty MeasurableSet.empty.nullMeasurableSet .rfl, g.empty]
  · rw [hz .univ MeasurableSet.univ.nullMeasurableSet .rfl, g.univ]
  · rw [hz ((hm E).inter (hm F)) (hE.inter hF) ((ht hE).symm.inter (ht hF).symm)]
    have hd := fun E : Set (∀ ξ, K ξ) => determinedBy_below_top E
    refine subset_antisymm (subset_inter ?_ ?_) (g.inter _ _ (hm E) (hm F) (hd _) (hd _))
    · exact g.mono _ _ ((hm E).inter (hm F)) (hm E) (hd _) (hd _) (ae_of_all _ fun _ h => h.1)
    · exact g.mono _ _ ((hm E).inter (hm F)) (hm F) (hd _) (hd _) (ae_of_all _ fun _ h => h.2)
  · exact hz (hm F) hE (h.trans (ht hF).symm)
  · exact EventuallyEq.trans (g.ae _ (hm E) (determinedBy_below_top _)).set_eq (ht hE)

/-- The compatibility of the densities with coordinatewise maps, at every point. -/
theorem compatDensity_coordMap {K' : L → Type w} [∀ ξ, MeasurableSpace (K' ξ)]
    (ν' : ∀ ξ, Measure (K' ξ)) [∀ ξ, IsProbabilityMeasure (ν' ξ)]
    [∀ ξ, Countable (K' ξ)] [∀ ξ, MeasurableSingletonClass (K' ξ)] {π : ∀ ξ, K' ξ → K ξ}
    (hpos : ∀ ξ a, ν ξ {a} ≠ 0) (hpos' : ∀ ξ a, ν' ξ {a} ≠ 0)
    (hπ : ∀ ξ, MeasurePreserving (π ξ) (ν' ξ) (ν ξ)) {E : Set (∀ ξ, K ξ)}
    (hE : NullMeasurableSet E (Measure.infinitePi ν)) :
    compatDensity ν' (coordMap π ⁻¹' E) = coordMap π ⁻¹' compatDensity ν E := by
  have hp := measurePreserving_coordMap ν ν' hπ
  have hm := measurableSet_toMeasurable (Measure.infinitePi ν) E
  rw [compatDensity, compatDensity, ← stage_coordMap ν ν' hpos hpos' hπ ⊤ hm
    (determinedBy_below_top _)]
  refine stage_top_congr ν' hpos' (measurableSet_toMeasurable _ _) (hp.measurable hm) ?_
  exact (hE.preimage hp.quasiMeasurePreserving).toMeasurable_ae_eq.trans
    (hp.quasiMeasurePreserving.preimage_ae_eq hE.toMeasurable_ae_eq.symm)

end Density

/-- **Proposition 2.** Let `L` be a well-ordered index set. To every product of finite nonempty
sets over `L`, with the uniform distributions on the factors, one can assign a lower density such
that the densities are compatible with all coordinatewise maps between two such products whose
components are measure preserving. -/
theorem exists_compatible_lowerDensities (L : Type u) [LinearOrder L] [WellFoundedLT L] :
    ∃ Φ : ∀ (K : L → Type v) [∀ ξ, Fintype (K ξ)] [∀ ξ, Nonempty (K ξ)]
        [∀ ξ, MeasurableSpace (K ξ)] [∀ ξ, DiscreteMeasurableSpace (K ξ)],
        Set (∀ ξ, K ξ) → Set (∀ ξ, K ξ),
      (∀ (K : L → Type v) [∀ ξ, Fintype (K ξ)] [∀ ξ, Nonempty (K ξ)]
        [∀ ξ, MeasurableSpace (K ξ)] [∀ ξ, DiscreteMeasurableSpace (K ξ)],
        IsLowerDensity (Measure.infinitePi fun ξ => ProbabilityTheory.uniformOn (univ : Set (K ξ)))
          (Φ K)) ∧
      ∀ (K K' : L → Type v) [∀ ξ, Fintype (K ξ)] [∀ ξ, Nonempty (K ξ)]
        [∀ ξ, MeasurableSpace (K ξ)] [∀ ξ, DiscreteMeasurableSpace (K ξ)]
        [∀ ξ, Fintype (K' ξ)] [∀ ξ, Nonempty (K' ξ)]
        [∀ ξ, MeasurableSpace (K' ξ)] [∀ ξ, DiscreteMeasurableSpace (K' ξ)]
        (π : ∀ ξ, K' ξ → K ξ),
        (∀ ξ, MeasurePreserving (π ξ) (ProbabilityTheory.uniformOn univ)
          (ProbabilityTheory.uniformOn univ)) →
        ∀ E, NullMeasurableSet E
          (Measure.infinitePi fun ξ => ProbabilityTheory.uniformOn (univ : Set (K ξ))) →
        Φ K' ((fun x ξ => π ξ (x ξ)) ⁻¹' E) = (fun x ξ => π ξ (x ξ)) ⁻¹' Φ K E := by
  have hpos : ∀ (A : Type v) [Fintype A] [Nonempty A] [MeasurableSpace A]
      [DiscreteMeasurableSpace A] (a : A), ProbabilityTheory.uniformOn (univ : Set A) {a} ≠ 0 := by
    intro A _ _ _ _ a
    rw [ProbabilityTheory.uniformOn_univ]
    simp
  refine ⟨fun K _ _ _ _ => compatDensity fun ξ => ProbabilityTheory.uniformOn (univ : Set (K ξ)),
    fun K _ _ _ _ => ?_, fun K K' _ _ _ _ _ _ _ _ π hπ E hE => ?_⟩
  · exact isLowerDensity_compatDensity _ fun ξ a => hpos (K ξ) a
  · exact compatDensity_coordMap _ _ (fun ξ a => hpos (K ξ) a) (fun ξ a => hpos (K' ξ) a) hπ hE

end LiftingsRespectCoordinates
