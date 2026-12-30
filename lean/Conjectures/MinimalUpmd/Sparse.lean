import Conjectures.MinimalUpmd.Marker
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.UniformOn
import Mathlib.Probability.ProductMeasure

/-!
# Legal sets that rarely meet a given finite set

Section 5 of the written proof.

* `prob_mem_le`: Lemma 5.
* `exists_sparse_legal`: Lemma 6. The random maximal set is built in rounds as in the written proof,
  but the rounds use independent coins instead of independent uniform numbers: an undecided point joins
  if its coin shows `true` and the coins of all its neighbours show `false`.
-/

namespace MinimalUpmd

open Set MeasureTheory Filter Topology
open scoped Pointwise ENNReal

variable {Γ : Type*} [Group Γ]

/-- **Lemma 5.** If the distribution of a random set `c` is invariant under left multiplication and
the sets `gD`, `g ∈ c`, are almost surely pairwise disjoint, then every point belongs to `c` with
probability at most `1/|D|`. -/
theorem prob_mem_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {c : Ω → Set Γ} (hc : Measurable c) (hinv : ∀ a : Γ, μ.map (fun ω => a • c ω) = μ.map c)
    {D : Set Γ} (hDf : D.Finite)
    (hD : ∀ᵐ ω ∂μ, ∀ g ∈ c ω, ∀ h ∈ c ω, g ≠ h → Disjoint (g • D) (h • D)) (g : Γ) :
    μ {ω | g ∈ c ω} ≤ 1 / (D.ncard : ℝ≥0∞) := by
  have hm : ∀ a : Γ, MeasurableSet {ω | a ∈ c ω} := fun a =>
    measurableSet_setOfPred.2 (measurable_set_iff.1 hc a)
  have hS : ∀ a : Γ, MeasurableSet {s : Set Γ | a ∈ s} := fun a =>
    measurableSet_setOfPred.2 (measurable_set_mem a)
  have h1 : ∀ a b : Γ, μ {ω | a ∈ c ω} = μ {ω | b ∈ c ω} := by
    intro a b
    have hm' : Measurable fun ω => (b * a⁻¹) • c ω := measurable_set_iff.2 fun x => by
      simpa only [mem_smul_set_iff_inv_smul_mem] using measurable_set_iff.1 hc _
    have := congrArg (fun ν => ν {s : Set Γ | b ∈ s}) (hinv (b * a⁻¹))
    simp only [Measure.map_apply hm' (hS b), Measure.map_apply hc (hS b), preimage_ofPred_eq,
      mem_smul_set_iff_inv_smul_mem] at this
    simpa using this
  have h2 : ∑ d ∈ hDf.toFinset, μ {ω | d⁻¹ ∈ c ω} ≤ 1 := by
    rw [← measure_biUnion_finset₀ ?_ fun d _ => (hm _).nullMeasurableSet]
    · exact prob_le_one
    · intro d hd d' hd' hne
      simp only [Finite.coe_toFinset] at hd hd'
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hD] with ω hω h
      refine Set.disjoint_left.1 (hω _ h.1 _ h.2 fun h => hne (inv_injective h)) 
        (⟨d, hd, by simp⟩ : (1 : Γ) ∈ d⁻¹ • D) ⟨d', hd', by simp⟩
  rw [Finset.sum_congr rfl fun d _ => h1 d⁻¹ g, Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_toFinset_card D hDf] at h2
  rcases eq_or_ne D.ncard 0 with h0 | h0
  · simp [h0]
  · rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast h0)) (.inl (by simp)), mul_comm]
    exact h2

/-! ### The random maximal set -/

section Rounds

/-- `g` and `h` are neighbours: `g ≠ h` and `gD₁` meets `hD₁`. -/
def Nb (D₁ : Set Γ) (g h : Γ) : Prop := g ≠ h ∧ ∃ d ∈ D₁, ∃ d' ∈ D₁, g * d = h * d'

variable {D₁ : Set Γ}

lemma Nb.symm {g h : Γ} (H : Nb D₁ g h) : Nb D₁ h g := by
  obtain ⟨h1, d, hd, d', hd', he⟩ := H
  exact ⟨h1.symm, d', hd', d, hd, he.symm⟩

lemma Nb.mul_left (a : Γ) {g h : Γ} : Nb D₁ (a * g) (a * h) ↔ Nb D₁ g h := by
  simp [Nb, mul_assoc]

lemma finite_nb (hD₁ : D₁.Finite) (g : Γ) : {h | Nb D₁ g h}.Finite := by
  refine ((hD₁.mul hD₁.inv).image (g * ·)).subset ?_
  rintro h ⟨-, d, hd, d', hd', he⟩
  exact ⟨d * d'⁻¹, mul_mem_mul hd (inv_mem_inv.2 hd'), by
    simp only; rw [← mul_assoc, he, mul_inv_cancel_right]⟩

/-- The coins under which an undecided point `g` joins in a round. -/
def Join (D₁ : Set Γ) (g : Γ) : Set (Γ → Bool) := {x | x g = true ∧ ∀ h, Nb D₁ g h → x h = false}

/-- The set after `i` rounds. -/
def rounds (D₁ : Set Γ) (ω : ℕ → Γ → Bool) : ℕ → Set Γ
  | 0 => ∅
  | i + 1 => rounds D₁ ω i ∪ {g | (∀ h, Nb D₁ g h → h ∉ rounds D₁ ω i) ∧ ω i ∈ Join D₁ g}

/-- The set after all rounds. -/
def limitSet (D₁ : Set Γ) (ω : ℕ → Γ → Bool) : Set Γ := ⋃ i, rounds D₁ ω i

lemma rounds_mono (ω : ℕ → Γ → Bool) : Monotone (rounds D₁ ω) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

lemma rounds_not_nb (ω : ℕ → Γ → Bool) (i : ℕ) :
    ∀ g ∈ rounds D₁ ω i, ∀ h ∈ rounds D₁ ω i, ¬ Nb D₁ g h := by
  induction i with
  | zero => intro g hg; exact absurd hg (notMem_empty g)
  | succ i ih =>
    rintro g (hg | hg) h (hh | hh) H
    · exact ih g hg h hh H
    · exact hh.1 g H.symm hg
    · exact hg.1 h H hh
    · have := hg.2.2 h H
      rw [hh.2.1] at this
      exact absurd this (by simp)

lemma limitSet_packed (ω : ℕ → Γ → Bool) : Packed D₁ (limitSet D₁ ω) := by
  intro g hg h hh d hd d' hd' he
  obtain ⟨i, hi⟩ := mem_iUnion.1 hg
  obtain ⟨j, hj⟩ := mem_iUnion.1 hh
  by_contra hne
  exact rounds_not_nb ω (max i j) g (rounds_mono ω (le_max_left _ _) hi) h
    (rounds_mono ω (le_max_right _ _) hj) ⟨hne, d, hd, d', hd', he⟩

lemma limitSet_maximal {ω : ℕ → Γ → Bool} (h1 : (1 : Γ) ∈ D₁) (hω : ∀ g, ∃ i, ω i ∈ Join D₁ g)
    (g : Γ) : ∃ h ∈ limitSet D₁ ω, ∃ d ∈ D₁, ∃ d' ∈ D₁, g * d = h * d' := by
  obtain ⟨i, hi⟩ := hω g
  by_cases h : ∀ h, Nb D₁ g h → h ∉ rounds D₁ ω i
  · exact ⟨g, mem_iUnion.2 ⟨i + 1, .inr ⟨h, hi⟩⟩, 1, h1, 1, h1, rfl⟩
  · push Not at h
    obtain ⟨h, hn, hh⟩ := h
    exact ⟨h, mem_iUnion.2 ⟨i, hh⟩, hn.2⟩

/-- Translation of the coins. -/
def moveCoins (a : Γ) (ω : ℕ → Γ → Bool) : ℕ → Γ → Bool := fun i g => ω i (a⁻¹ * g)

lemma rounds_move (a : Γ) (ω : ℕ → Γ → Bool) (i : ℕ) :
    rounds D₁ (moveCoins a ω) i = a • rounds D₁ ω i := by
  induction i with
  | zero => simp [rounds]
  | succ i ih =>
    ext g
    have hn : ∀ p : Γ → Prop, (∀ h, Nb D₁ g h → p (a⁻¹ * h)) ↔ ∀ h, Nb D₁ (a⁻¹ * g) h → p h := by
      intro p
      constructor
      · intro H h hh
        have := H (a * h) (by rwa [← Nb.mul_left a, mul_inv_cancel_left] at hh)
        simpa using this
      · exact fun H h hh => H _ ((Nb.mul_left _).2 hh)
    simp only [rounds, ih, mem_union, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_ofPred_eq,
      Join, moveCoins]
    rw [hn fun h => h ∉ rounds D₁ ω i, hn fun h => ω i h = false]

lemma limitSet_move (a : Γ) (ω : ℕ → Γ → Bool) :
    limitSet D₁ (moveCoins a ω) = a • limitSet D₁ ω := by
  simp only [limitSet, rounds_move, smul_set_iUnion]

variable [Countable Γ]

lemma measurableSet_join (g : Γ) : MeasurableSet (Join D₁ g) := by
  have : Join D₁ g = {x | x g = true} ∩ ⋂ h : Γ, ⋂ _ : Nb D₁ g h, {x : Γ → Bool | x h = false} := by
    ext x; simp [Join]
  rw [this]
  exact (measurable_pi_apply g (measurableSet_singleton true)).inter
    (MeasurableSet.iInter fun h : Γ =>
      MeasurableSet.iInter fun _ : Nb D₁ g h => measurable_pi_apply h (measurableSet_singleton false))

lemma measurableSet_rounds (i : ℕ) (g : Γ) : MeasurableSet {ω | g ∈ rounds D₁ ω i} := by
  induction i generalizing g with
  | zero => simp [rounds]
  | succ i ih =>
    have : {ω | g ∈ rounds D₁ ω (i + 1)} = {ω | g ∈ rounds D₁ ω i} ∪
        ((⋂ h, ⋂ _ : Nb D₁ g h, {ω | h ∈ rounds D₁ ω i}ᶜ) ∩ (fun ω => ω i) ⁻¹' Join D₁ g) := by
      ext ω; simp [rounds]
    rw [this]
    exact (ih g).union ((MeasurableSet.iInter fun h : Γ =>
      MeasurableSet.iInter fun _ : Nb D₁ g h => (ih h).compl).inter
      (measurable_pi_apply i (measurableSet_join g)))

lemma measurable_limitSet : Measurable (limitSet D₁ : (ℕ → Γ → Bool) → Set Γ) := by
  refine measurable_set_iff.2 fun g => measurableSet_setOfPred.1 ?_
  have : {ω | g ∈ limitSet D₁ ω} = ⋃ i, {ω | g ∈ rounds D₁ ω i} := by ext; simp [limitSet]
  rw [this]
  exact .iUnion fun i => measurableSet_rounds i g

/-- The law of one coin. -/
noncomputable def coin : Measure Bool := ProbabilityTheory.uniformOn univ

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma coin_ne_zero (b : Bool) : coin {b} ≠ 0 := by
  rw [coin, Ne, ProbabilityTheory.uniformOn_eq_zero_iff finite_univ]
  simp

variable (Γ) in
/-- The law of the coins of one round. -/
noncomputable def roundLaw : Measure (Γ → Bool) := Measure.infinitePi fun _ => coin

instance : IsProbabilityMeasure (roundLaw Γ) := by unfold roundLaw; infer_instance

variable (Γ) in
/-- The law of all coins. -/
noncomputable def law : Measure (ℕ → Γ → Bool) := Measure.infinitePi fun _ => roundLaw Γ

instance : IsProbabilityMeasure (law Γ) := by unfold law; infer_instance

omit [Countable Γ] in
lemma roundLaw_map (a : Γ) : (roundLaw Γ).map (fun x g => x (a⁻¹ * g)) = roundLaw Γ := by
  have h := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Γ => coin) (Equiv.mulLeft a)
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Γ => Bool) (Equiv.mulLeft a)) =
      fun x g => x (a⁻¹ * g) := by
    funext x g
    have := Equiv.piCongrLeft_apply_apply (fun _ : Γ => Bool) (Equiv.mulLeft a) x (a⁻¹ * g)
    simpa [MeasurableEquiv.coe_piCongrLeft] using this
  rwa [he] at h

omit [Countable Γ] in
lemma measurable_moveCoins (a : Γ) : Measurable (moveCoins a) := by
  unfold moveCoins
  fun_prop

omit [Countable Γ] in
lemma law_map (a : Γ) : (law Γ).map (moveCoins a) = law Γ := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => roundLaw Γ)
    (f := fun _ (x : Γ → Bool) g => x (a⁻¹ * g)) (fun _ => by fun_prop)
  simp only [roundLaw_map] at h
  exact h

omit [Countable Γ] in
lemma roundLaw_join_ne_zero (hD₁ : D₁.Finite) (g : Γ) : roundLaw Γ (Join D₁ g) ≠ 0 := by
  classical
  have hsub : (((insert g (finite_nb hD₁ g).toFinset : Finset Γ) : Set Γ).pi fun h =>
      ({decide (h = g)} : Set Bool)) ⊆ Join D₁ g := by
    intro x hx
    refine ⟨by simpa using hx g (by simp), fun h hh => ?_⟩
    have := hx h (by simp [hh])
    simpa [hh.1.symm] using this
  refine fun h0 => ?_
  have := measure_mono_null hsub h0
  rw [roundLaw, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
    Finset.prod_eq_zero_iff] at this
  obtain ⟨h, -, hh⟩ := this
  exact coin_ne_zero _ hh

lemma ae_join (hD₁ : D₁.Finite) : ∀ᵐ ω ∂law Γ, ∀ g, ∃ i, ω i ∈ Join D₁ g := by
  rw [ae_all_iff]
  intro g
  rw [ae_iff]
  have hlt : roundLaw Γ (Join D₁ g)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_join g)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (roundLaw_join_ne_zero hD₁ g)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) fun r => ?_)
    zero_le
  calc law Γ {ω | ¬ ∃ i, ω i ∈ Join D₁ g}
      ≤ law Γ (((Finset.range r : Finset ℕ) : Set ℕ).pi fun _ => (Join D₁ g)ᶜ) :=
        measure_mono fun ω hω i _ hi => hω ⟨i, hi⟩
    _ = roundLaw Γ (Join D₁ g)ᶜ ^ r := by
        rw [law, Measure.infinitePi_pi _ fun _ _ => (measurableSet_join g).compl]
        simp

/-- **Lemma 6.** For finite sets `F`, `V` there is a legal set `c` with
`|F ∩ cV| ≤ |F| |V| / |D|`. Of condition (3) only `D ⊆ D₁` and `D₁D₁⁻¹ ⊆ E` are used. -/
theorem exists_sparse_legal {D D₁ E F V : Set Γ} (hD₁ : D₁.Finite) (h1 : (1 : Γ) ∈ D₁) (hD : D ⊆ D₁)
    (hE : D₁ * D₁⁻¹ ⊆ E) (hF : F.Finite) (hV : V.Finite) :
    ∃ c, Legal D E c ∧ ((F ∩ (c * V)).ncard : ℝ≥0∞) ≤ F.ncard * V.ncard / D.ncard := by
  classical
  have hm : ∀ a : Γ, MeasurableSet {ω | a ∈ limitSet D₁ ω} := fun a =>
    measurableSet_setOfPred.2 (measurable_set_iff.1 measurable_limitSet a)
  let X : (ℕ → Γ → Bool) → ℝ≥0∞ := fun ω => ∑ f ∈ hF.toFinset, ∑ v ∈ hV.toFinset,
    {ω | f * v⁻¹ ∈ limitSet D₁ ω}.indicator 1 ω
  have hX : ∫⁻ ω, X ω ∂law Γ ≤ F.ncard * V.ncard / D.ncard := by
    have hi : ∀ a : Γ, Measurable ({ω | a ∈ limitSet D₁ ω}.indicator (1 : (ℕ → Γ → Bool) → ℝ≥0∞)) :=
      fun a => measurable_one.indicator (hm a)
    simp only [X]
    rw [lintegral_finsetSum _ fun f _ => Finset.measurable_sum _ fun v _ => hi _]
    simp only [lintegral_finsetSum _ fun v _ => hi _, lintegral_indicator_one (hm _)]
    have hp : ∀ a : Γ, law Γ {ω | a ∈ limitSet D₁ ω} ≤ 1 / (D.ncard : ℝ≥0∞) := by
      refine prob_mem_le (law Γ) measurable_limitSet (fun a => ?_) (hD₁.subset hD)
        (.of_forall fun ω => packed_iff.1 ((limitSet_packed ω).mono hD))
      simp only [← limitSet_move]
      rw [show (fun ω => limitSet D₁ (moveCoins a ω)) = limitSet D₁ ∘ moveCoins a from rfl,
        ← Measure.map_map measurable_limitSet (measurable_moveCoins a), law_map]
    calc _ ≤ ∑ f ∈ hF.toFinset, ∑ v ∈ hV.toFinset, 1 / (D.ncard : ℝ≥0∞) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun v _ => hp _
      _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card F hF,
            ← ncard_eq_toFinset_card V hV]
          rw [← mul_assoc, mul_one_div]
  obtain ⟨ω, hω, hle⟩ := exists_notMem_null_le_lintegral (μ := law Γ) (f := X)
    (Finset.measurable_sum _ fun f _ => Finset.measurable_sum _ fun v _ =>
      measurable_one.indicator (hm _)).aemeasurable (ae_join hD₁)
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hω
  refine ⟨limitSet D₁ ω, legal_of_maximal hD hE (limitSet_packed ω) (limitSet_maximal h1 hω),
    le_trans ?_ (hle.trans hX)⟩
  have h2 : (F ∩ (limitSet D₁ ω * V)).ncard ≤
      ∑ f ∈ hF.toFinset, ∑ v ∈ hV.toFinset, if f * v⁻¹ ∈ limitSet D₁ ω then 1 else 0 := by
    rw [ncard_eq_toFinset_card _ (hF.inter_of_left _), Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum (g := fun f => ∑ v ∈ hV.toFinset,
      if f * v⁻¹ ∈ limitSet D₁ ω then 1 else 0) fun f hf => ?_).trans
      (Finset.sum_le_sum_of_subset fun f hf => ?_)
    · simp only [Finite.mem_toFinset] at hf
      obtain ⟨-, g, hg, v, hv, rfl⟩ := hf
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hV.mem_toFinset.2 hv))
      simp [hg]
    · simp only [Finite.mem_toFinset] at hf ⊢
      exact hf.1
  refine (Nat.cast_le.2 h2).trans_eq ?_
  simp only [X, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  push_cast
  rfl

end Rounds

end MinimalUpmd
