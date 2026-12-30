import Conjectures.MinimalUpmd.OrnsteinWeiss
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.PartitionOfUnity

/-!
# The mean dimension of an open cover

Definitions 4.45 and 4.46 of García-Ramos and Li, *Local entropy theory and applications*.

* `coverOrd`, `coverDim`: the numbers `ord(𝒱)` and `D(𝒰)`.
* `joinCover F U`: the join of the covers `g⁻¹𝒰`, `g ∈ F`.
* `HasMeanDimension U L`: `D(𝒰^{Fₙ})/|Fₙ|` tends to `L` along every Følner sequence.
* `UniformlyPositiveMeanDimension`: every standard open cover has a positive mean dimension.
* `exists_hasMeanDimension`: the mean dimension of every finite open cover of a compact Hausdorff
  space exists. This rests on `coverDim_joinCover_union`, the subadditivity of `D`.
-/

namespace MinimalUpmd

open Set Filter Topology
open scoped Pointwise

section Definitions

variable {X : Type*}

/-- `V` refines `U`: every member of `V` is contained in a member of `U`. -/
def Refines (V U : Set (Set X)) : Prop := ∀ v ∈ V, ∃ u ∈ U, v ⊆ u

/-- `ord(𝒱)`: the maximal number of members of `𝒱` with a common point, minus `1`. -/
noncomputable def coverOrd (V : Set (Set X)) : ℕ := (⨆ x, {v ∈ V | x ∈ v}.ncard) - 1

variable [TopologicalSpace X]

/-- `U` is a finite open cover of `X`. -/
structure IsFiniteOpenCover (U : Set (Set X)) : Prop where
  finite : U.Finite
  isOpen : ∀ u ∈ U, IsOpen u
  cover : ⋃₀ U = univ

/-- `D(𝒰)`: the minimum of `ord(𝒱)` over all finite open covers `𝒱` that refine `𝒰`. -/
noncomputable def coverDim (U : Set (Set X)) : ℕ :=
  sInf {k | ∃ V, IsFiniteOpenCover V ∧ Refines V U ∧ coverOrd V = k}

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

omit [TopologicalSpace X] in
/-- The join of the covers `g⁻¹𝒰` for `g ∈ F`. Its members are the intersections `⋂ g ∈ F, g⁻¹(f g)`
with `f g ∈ 𝒰`. -/
def joinCover (F : Finset Γ) (U : Set (Set X)) : Set (Set X) :=
  {v | ∃ f : Γ → Set X, (∀ g ∈ F, f g ∈ U) ∧ v = ⋂ g ∈ F, g⁻¹ • f g}

variable (Γ) in
/-- The mean dimension of the action of `Γ` on `X` with respect to the cover `𝒰` is `L`: the numbers
`D(𝒰^{Fₙ})/|Fₙ|` tend to `L` for every Følner sequence. This is meant for amenable groups; without a
Følner sequence the condition is empty. -/
def HasMeanDimension (U : Set (Set X)) (L : ℝ) : Prop :=
  ∀ F : ℕ → Finset Γ, IsFolner F →
    Tendsto (fun n => (coverDim (joinCover (F n) U) : ℝ) / (F n).card) atTop (𝓝 L)

/-- A **standard** open cover: two open sets, neither of them dense, that cover the space. -/
def IsStandardCover (U : Set (Set X)) : Prop :=
  ∃ U₀ U₁ : Set X, U = {U₀, U₁} ∧ IsOpen U₀ ∧ IsOpen U₁ ∧ U₀ ∪ U₁ = univ ∧ ¬ Dense U₀ ∧ ¬ Dense U₁

/-- The action has **uniformly positive mean dimension**: every standard open cover has a mean
dimension, and it is positive. -/
def UniformlyPositiveMeanDimension (Γ X : Type*) [Group Γ] [TopologicalSpace X] [MulAction Γ X] : Prop :=
  ∀ U : Set (Set X), IsStandardCover U → ∃ L : ℝ, 0 < L ∧ HasMeanDimension Γ U L

end Definitions

section Basic

variable {X : Type*} [TopologicalSpace X] {U V : Set (Set X)}

omit [TopologicalSpace X] in
lemma bddAbove_mult (hV : V.Finite) : BddAbove (range fun x => {v ∈ V | x ∈ v}.ncard) :=
  ⟨V.ncard, by rintro _ ⟨x, rfl⟩; exact ncard_le_ncard (sep_subset _ _) hV⟩

omit [TopologicalSpace X] in
lemma ncard_le_coverOrd (hV : V.Finite) (x : X) : {v ∈ V | x ∈ v}.ncard ≤ coverOrd V + 1 := by
  have := le_ciSup (bddAbove_mult hV) x
  unfold coverOrd
  omega

omit [TopologicalSpace X] in
lemma coverOrd_le {k : ℕ} (h : ∀ x, {v ∈ V | x ∈ v}.ncard ≤ k + 1) : coverOrd V ≤ k := by
  have : ⨆ x, {v ∈ V | x ∈ v}.ncard ≤ k + 1 := by
    rcases isEmpty_or_nonempty X with hX | hX
    · simp
    · exact ciSup_le h
  unfold coverOrd
  omega

lemma coverDim_le (hV : IsFiniteOpenCover V) (hVU : Refines V U) {k : ℕ}
    (h : ∀ x, {v ∈ V | x ∈ v}.ncard ≤ k + 1) : coverDim U ≤ k := by
  have h1 : coverDim U ≤ coverOrd V := Nat.sInf_le ⟨V, hV, hVU, rfl⟩
  exact h1.trans (coverOrd_le h)

/-- The minimum in the definition of `D(𝒰)` is attained. -/
lemma exists_coverDim (hU : IsFiniteOpenCover U) : ∃ V, IsFiniteOpenCover V ∧ Refines V U ∧
    ∀ x, {v ∈ V | x ∈ v}.ncard ≤ coverDim U + 1 := by
  have hne : {k | ∃ V, IsFiniteOpenCover V ∧ Refines V U ∧ coverOrd V = k}.Nonempty :=
    ⟨coverOrd U, U, hU, fun u hu => ⟨u, hu, subset_rfl⟩, rfl⟩
  obtain ⟨V, hV, hVU, h⟩ : ∃ V, IsFiniteOpenCover V ∧ Refines V U ∧ coverOrd V = coverDim U :=
    Nat.sInf_mem hne
  refine ⟨V, hV, hVU, fun x => ?_⟩
  have := ncard_le_coverOrd hV.finite x
  rwa [h] at this

lemma coverDim_mono {U' : Set (Set X)} (hU' : IsFiniteOpenCover U') (h : Refines U' U) :
    coverDim U ≤ coverDim U' := by
  obtain ⟨V, hV, hVU, hk⟩ := exists_coverDim hU'
  refine coverDim_le hV (fun v hv => ?_) hk
  obtain ⟨u', hu', hvu⟩ := hVU v hv
  obtain ⟨u, hu, huu⟩ := h u' hu'
  exact ⟨u, hu, hvu.trans huu⟩

lemma IsFiniteOpenCover.exists_mem (hU : IsFiniteOpenCover U) (x : X) : ∃ u ∈ U, x ∈ u :=
  mem_sUnion.1 (hU.cover ▸ mem_univ x)

end Basic

/-! ### Subadditivity of `D` -/

section Subadditive

variable {X : Type*} [TopologicalSpace X]

/-- Functions `f v ≥ 0`, `v ∈ V`, with supports in the members of a finite open cover and with
`max f v = 1` at every point. -/
lemma exists_max_partition [NormalSpace X] {V : Set (Set X)} (hV : IsFiniteOpenCover V) :
    ∃ f : V → X → ℝ, (∀ v, Continuous (f v)) ∧ (∀ v x, 0 < f v x → x ∈ (v : Set X)) ∧
      (∀ v x, f v x ≤ 1) ∧ ∀ x, ∃ v, f v x = 1 := by
  have := hV.finite.fintype
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (isClosed_univ (X := X))
    (fun v : V => (v : Set X)) (fun v => hV.isOpen v v.2) (locallyFinite_of_finite _) fun x _ => by
      obtain ⟨v, hv, hx⟩ := hV.exists_mem x
      exact mem_iUnion.2 ⟨⟨v, hv⟩, hx⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ x => hX.elim x, fun _ x => hX.elim x,
      fun x => hX.elim x⟩
  obtain ⟨v₀, hv₀, -⟩ := hV.exists_mem x₀
  have hne : (Finset.univ : Finset V).Nonempty := ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
  let m : X → ℝ := fun x => Finset.univ.sup' hne fun v => f v x
  have hm : Continuous m := Continuous.finset_sup'_apply hne fun v _ => (f v).continuous
  have hle : ∀ v x, f v x ≤ m x := fun v x =>
    Finset.le_sup' (fun v => f v x) (Finset.mem_univ v)
  have hpos : ∀ x, 0 < m x := by
    intro x
    by_contra h
    have h1 : ∑ v, f v x = 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)
    have h2 : ∑ v, f v x ≤ 0 := Finset.sum_nonpos fun v _ => (hle v x).trans (not_lt.1 h)
    linarith
  refine ⟨fun v x => f v x / m x, fun v => (f v).continuous.div hm fun x => (hpos x).ne',
    fun v x hx => ?_, fun v x => (div_le_one (hpos x)).2 (hle v x), fun x => ?_⟩
  · refine hf v (subset_tsupport _ fun h => ?_)
    simp only [h, zero_div, lt_self_iff_false] at hx
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' hne fun v => f v x
    exact ⟨v, by rw [div_eq_one_iff_eq (hpos x).ne']; exact hv.symm⟩

/-- **Subadditivity.** If `𝒱` and `𝒱'` are finite open covers with multiplicities at most `k + 1` and
`l + 1`, there is a finite open cover with multiplicity at most `k + l + 1` whose members are contained
in sets `v ∩ v'`.

With functions `f v`, `g w` as in `exists_max_partition` the new cover consists of the sets of all `x`
for which some level `s` in `(0,1)` separates `{f v}, {g w}` into prescribed sets `S`, `R` of larger
values and their complements. The pairs `(S, R)` that belong to a point form a chain. -/
lemma exists_common_refinement [NormalSpace X] {V V' : Set (Set X)} (hV : IsFiniteOpenCover V)
    (hV' : IsFiniteOpenCover V') {k l : ℕ} (hk : ∀ x, {v ∈ V | x ∈ v}.ncard ≤ k + 1)
    (hl : ∀ x, {v ∈ V' | x ∈ v}.ncard ≤ l + 1) : ∃ W, IsFiniteOpenCover W ∧
      (∀ w ∈ W, ∃ v ∈ V, ∃ v' ∈ V', w ⊆ v ∩ v') ∧ ∀ x, {w ∈ W | x ∈ w}.ncard ≤ k + l + 1 := by
  classical
  have := hV.finite.fintype
  have := hV'.finite.fintype
  obtain ⟨f, hf, hfs, hf1, hfm⟩ := exists_max_partition hV
  obtain ⟨g, hg, hgs, hg1, hgm⟩ := exists_max_partition hV'
  -- the two families as one family
  let F : V ⊕ V' → X → ℝ := Sum.elim f g
  have hF : ∀ i, Continuous (F i) := by rintro (i | i); exacts [hf i, hg i]
  have hF1 : ∀ i x, F i x ≤ 1 := by rintro (i | i) x; exacts [hf1 i x, hg1 i x]
  let P : Finset (V ⊕ V') → Set X := fun S =>
    {x | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (∀ i ∈ S, s < F i x) ∧ ∀ i ∉ S, F i x < s}
  have hPo : ∀ S, IsOpen (P S) := by
    intro S
    have : P S = ⋃ s : Ioo (0 : ℝ) 1, (⋂ i ∈ S, {x | (s : ℝ) < F i x}) ∩
        ⋂ i ∈ Sᶜ, {x | F i x < s} := by
      ext x
      simp only [P, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_compl]
      exact ⟨fun ⟨s, h0, h1, h⟩ => ⟨⟨s, h0, h1⟩, h⟩, fun ⟨s, h⟩ => ⟨s, s.2.1, s.2.2, h⟩⟩
    rw [this]
    exact isOpen_iUnion fun s => (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hF i)).inter
      (isOpen_biInter_finset fun i _ => isOpen_lt (hF i) continuous_const)
  have hPv : ∀ S x, x ∈ P S → (∃ v, Sum.inl v ∈ S) ∧ ∃ v, Sum.inr v ∈ S := by
    rintro S x ⟨s, -, hs1, -, h2⟩
    obtain ⟨v, hv⟩ := hfm x
    obtain ⟨v', hv'⟩ := hgm x
    refine ⟨⟨v, ?_⟩, v', ?_⟩ <;> by_contra h
    · exact absurd ((h2 _ h).trans hs1) (by simp [F, hv])
    · exact absurd ((h2 _ h).trans hs1) (by simp [F, hv'])
  refine ⟨P '' {S | (P S).Nonempty}, ⟨(toFinite _).image P, ?_, ?_⟩, ?_, fun x => ?_⟩
  · rintro _ ⟨S, -, rfl⟩; exact hPo S
  · refine eq_univ_of_forall fun x => ?_
    -- a level that is not a value
    obtain ⟨s, hs, hsv⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite
      (finite_range fun i => F i x)
    have hx : x ∈ P (Finset.univ.filter fun i => s < F i x) :=
      ⟨s, hs.1, hs.2, fun i hi => (Finset.mem_filter.1 hi).2, fun i hi =>
        lt_of_le_of_ne (by simpa using hi) fun h => hsv ⟨i, h⟩⟩
    exact ⟨_, ⟨_, ⟨x, hx⟩, rfl⟩, hx⟩
  · rintro _ ⟨S, ⟨x, hx⟩, rfl⟩
    obtain ⟨⟨v, hv⟩, v', hv'⟩ := hPv S x hx
    refine ⟨v, v.2, v', v'.2, fun y ⟨s, hs0, _, h1, _⟩ => ⟨?_, ?_⟩⟩
    · exact hfs v y (hs0.trans (h1 _ hv))
    · exact hgs v' y (hs0.trans (h1 _ hv'))
  · -- the pairs at `x` form a chain, and their sizes lie between `2` and `k + l + 2`
    let A : Finset (Finset (V ⊕ V')) := Finset.univ.filter fun S => x ∈ P S
    have hsub : {w ∈ P '' {S | (P S).Nonempty} | x ∈ w} ⊆ P '' (A : Set (Finset (V ⊕ V'))) := by
      rintro _ ⟨⟨S, -, rfl⟩, hx⟩
      exact ⟨S, by simpa [A] using hx, rfl⟩
    refine (ncard_le_ncard hsub ((toFinite _).image P)).trans
      ((ncard_image_le (toFinite _)).trans ?_)
    rw [ncard_coe_finset]
    have hinj : InjOn Finset.card (A : Set (Finset (V ⊕ V'))) := by
      intro S hS S' hS' hcard
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hS hS'
      obtain ⟨s, -, -, h1, h2⟩ := hS
      obtain ⟨s', -, -, h1', h2'⟩ := hS'
      rcases le_total s s' with h | h
      · refine (Finset.eq_of_subset_of_card_le (fun i hi => ?_) hcard.le).symm
        by_contra hi'
        exact absurd (h2 i hi') (not_lt.2 (h.trans (h1' i hi).le))
      · refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) hcard.ge
        by_contra hi'
        exact absurd (h2' i hi') (not_lt.2 (h.trans (h1 i hi).le))
    have hmaps : ∀ S ∈ A, S.card ∈ Finset.Icc 2 (k + l + 2) := by
      intro S hS
      have hxS : x ∈ P S := (Finset.mem_filter.1 hS).2
      obtain ⟨⟨v, hv⟩, v', hv'⟩ := hPv S x hxS
      obtain ⟨s, hs0, -, h1, -⟩ := hxS
      have hc := Finset.card_toLeft_add_card_toRight (u := S)
      have h3 : 0 < S.toLeft.card := Finset.card_pos.2 ⟨v, by simpa using hv⟩
      have h4 : 0 < S.toRight.card := Finset.card_pos.2 ⟨v', by simpa using hv'⟩
      have h5 : S.toLeft.card ≤ k + 1 := by
        refine le_trans ?_ (hk x)
        rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
        refine ncard_le_ncard ?_ (hV.finite.subset (sep_subset _ _))
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u.2, hfs u x (hs0.trans (h1 (.inl u) (by simpa using hu)))⟩
      have h6 : S.toRight.card ≤ l + 1 := by
        refine le_trans ?_ (hl x)
        rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
        refine ncard_le_ncard ?_ (hV'.finite.subset (sep_subset _ _))
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u.2, hgs u x (hs0.trans (h1 (.inr u) (by simpa using hu)))⟩
      rw [Finset.mem_Icc]
      omega
    have := Finset.card_le_card_of_injOn Finset.card hmaps hinj
    rw [Nat.card_Icc] at this
    omega

end Subadditive

/-! ### Existence of the mean dimension -/

section Join

variable {X : Type*} [TopologicalSpace X] {Γ : Type*} [Group Γ] [MulAction Γ X]

lemma joinCover_isFiniteOpenCover [ContinuousConstSMul Γ X] {U : Set (Set X)}
    (hU : IsFiniteOpenCover U) (F : Finset Γ) : IsFiniteOpenCover (joinCover F U) where
  finite := by
    have := hU.finite.to_subtype
    refine (finite_range fun f : F → U => ⋂ g : F, (g : Γ)⁻¹ • (f g : Set X)).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun g => ⟨f g, hf g g.2⟩, by simp [iInter_subtype]⟩
  isOpen := by
    rintro _ ⟨f, hf, rfl⟩
    exact isOpen_biInter_finset fun g hg => (hU.isOpen _ (hf g hg)).smul _
  cover := by
    refine eq_univ_of_forall fun x => ?_
    choose f hf hxf using fun g : Γ => hU.exists_mem (g • x)
    refine ⟨_, ⟨f, fun g _ => hf g, rfl⟩, mem_iInter₂.2 fun g _ => ?_⟩
    simpa [mem_smul_set_iff_inv_smul_mem] using hxf g

omit [TopologicalSpace X] in
lemma joinCover_refines {U : Set (Set X)} {F F' : Finset Γ} (h : F ⊆ F') :
    Refines (joinCover F' U) (joinCover F U) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, ⟨f, fun g hg => hf g (h hg), rfl⟩, biInter_subset_biInter_left h⟩

open scoped Classical in
/-- The numbers `D(𝒰^F)` are subadditive in `F`. -/
lemma coverDim_joinCover_union [NormalSpace X] [ContinuousConstSMul Γ X] {U : Set (Set X)}
    (hU : IsFiniteOpenCover U) (F F' : Finset Γ) :
    coverDim (joinCover (F ∪ F') U) ≤ coverDim (joinCover F U) + coverDim (joinCover F' U) := by
  obtain ⟨V, hV, hVU, hk⟩ := exists_coverDim (joinCover_isFiniteOpenCover hU F)
  obtain ⟨V', hV', hVU', hl⟩ := exists_coverDim (joinCover_isFiniteOpenCover hU F')
  obtain ⟨W, hW, hWV, hm⟩ := exists_common_refinement hV hV' hk hl
  refine coverDim_le hW (fun w hw => ?_) hm
  obtain ⟨v, hv, v', hv', hwv⟩ := hWV w hw
  obtain ⟨_, ⟨f, hf, rfl⟩, hvf⟩ := hVU v hv
  obtain ⟨_, ⟨f', hf', rfl⟩, hvf'⟩ := hVU' v' hv'
  refine ⟨_, ⟨fun g => if g ∈ F then f g else f' g, fun g hg => ?_, rfl⟩, fun x hx => ?_⟩
  · by_cases h : g ∈ F
    · simpa [h] using hf g h
    · simpa [h] using hf' g ((Finset.mem_union.1 hg).resolve_left h)
  · refine mem_iInter₂.2 fun g hg => ?_
    by_cases h : g ∈ F
    · simpa only [h, ite_true] using mem_iInter₂.1 (hvf (hwv hx).1) g h
    · simpa only [h, ite_false] using
        mem_iInter₂.1 (hvf' (hwv hx).2) g ((Finset.mem_union.1 hg).resolve_left h)

/-- One half of the right invariance of `D(𝒰^F)`. -/
lemma coverDim_joinCover_tr_le [ContinuousConstSMul Γ X] {U : Set (Set X)}
    (hU : IsFiniteOpenCover U) (F : Finset Γ) (c : Γ) :
    coverDim (joinCover (tr F c) U) ≤ coverDim (joinCover F U) := by
  classical
  obtain ⟨V, hV, hVU, hk⟩ := exists_coverDim (joinCover_isFiniteOpenCover hU F)
  refine coverDim_le (V := (fun v => c⁻¹ • v) '' V) ⟨hV.finite.image _, ?_, ?_⟩ ?_ fun x => ?_
  · rintro _ ⟨v, hv, rfl⟩; exact (hV.isOpen v hv).smul _
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨v, hv, hx⟩ := hV.exists_mem (c • x)
    exact ⟨_, ⟨v, hv, rfl⟩, by simpa [mem_smul_set_iff_inv_smul_mem] using hx⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hvf⟩ := hVU v hv
    refine ⟨_, ⟨fun g => f (g * c⁻¹), fun g hg => ?_, rfl⟩, fun x hx => mem_iInter₂.2 fun g hg => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      simpa using hf a ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      rw [mem_smul_set_iff_inv_smul_mem, inv_inv] at hx
      have := mem_iInter₂.1 (hvf hx) a ha
      rw [mem_smul_set_iff_inv_smul_mem, inv_inv] at this ⊢
      simpa [mul_smul] using this
  · refine le_trans ?_ (hk (c • x))
    refine le_trans (ncard_le_ncard (t := (fun v => c⁻¹ • v) '' {v ∈ V | c • x ∈ v}) ?_
      ((hV.finite.subset (sep_subset _ _)).image _))
      (ncard_image_le (hV.finite.subset (sep_subset _ _)))
    rintro _ ⟨⟨v, hv, rfl⟩, hx⟩
    exact ⟨v, ⟨hv, by simpa [mem_smul_set_iff_inv_smul_mem] using hx⟩, rfl⟩

lemma coverDim_joinCover_tr [ContinuousConstSMul Γ X] {U : Set (Set X)}
    (hU : IsFiniteOpenCover U) (F : Finset Γ) (c : Γ) :
    coverDim (joinCover (tr F c) U) = coverDim (joinCover F U) := by
  refine le_antisymm (coverDim_joinCover_tr_le hU F c) ?_
  have h := coverDim_joinCover_tr_le hU (tr F c) c⁻¹
  have : tr (tr F c) c⁻¹ = F := by
    ext g; simp [tr]
  rwa [this] at h

lemma coverDim_joinCover_empty (U : Set (Set X)) : coverDim (joinCover (∅ : Finset Γ) U) = 0 := by
  refine Nat.le_zero.1 (coverDim_le (V := {univ}) ⟨finite_singleton _, by simp, by simp⟩ ?_ fun x => ?_)
  · rintro _ rfl
    exact ⟨univ, ⟨fun _ => ∅, by simp, by simp⟩, subset_rfl⟩
  · exact (ncard_le_ncard (sep_subset _ _) (finite_singleton _)).trans (by simp)

/-- **The mean dimension exists**: for an action of an amenable group on a compact Hausdorff space and a
finite open cover `𝒰`, the numbers `D(𝒰^{Fₙ})/|Fₙ|` converge along every Følner sequence, and the
limit does not depend on the sequence. -/
theorem exists_hasMeanDimension [CompactSpace X] [T2Space X] [ContinuousConstSMul Γ X]
    (hΓ : IsAmenable Γ) {U : Set (Set X)} (hU : IsFiniteOpenCover U) :
    ∃ L : ℝ, HasMeanDimension Γ U L := by
  classical
  refine exists_folner_limit (φ := fun F => (coverDim (joinCover F U) : ℝ)) hΓ
    (fun _ => Nat.cast_nonneg _) (by simp [coverDim_joinCover_empty]) (fun A B h => ?_)
    (fun A B => ?_) fun A c => ?_
  · exact Nat.cast_le.2 (coverDim_mono (joinCover_isFiniteOpenCover hU B) (joinCover_refines h))
  · exact_mod_cast coverDim_joinCover_union hU A B
  · exact Nat.cast_inj.2 (coverDim_joinCover_tr hU A c)

end Join

end MinimalUpmd
