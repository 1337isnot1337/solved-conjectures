import Conjectures.FreeGroupsSuitableSets.Scattered
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Theorem 2: compact spaces of cardinality less than the continuum

The independence proof has two halves. Under the continuum hypothesis every compact Hausdorff space
of cardinality less than `𝔠` is countable, and `F(X)` and `A(X)` have suitable sets
(`theorem_2_yes`). The combinatorial principle (P), which is `PrincipleP`, gives a compact
Hausdorff space of cardinality `ℵ₁` for which neither group has a suitable set (`theorem_2_no`).

The consistency of (P) with `ℵ₁ < 𝔠` is proved by forcing in the written proof (Lemma 4), and this
is not formalized. The parts of Lemma 4 without forcing are proved here: the choice of the ordinal
`δ` (`exists_delta`), the density argument (`guessing_mem_residual`), and the conclusion that (P)
holds for functions `r δ : ℕ → ℕ` that are generic in the sense needed (`principleP_of_generic`).
-/

universe u v

open Set Filter Topology Cardinal
open EGHShelahGraphAvoidance (Omega1 mk_omega1 exists_upper countable_Iio countable_Iic)
open BohrSuitableSets (Limits exists_closure_point exists_between_of_mem_limits
  exists_lt_of_mem_limits)

namespace FreeGroupsSuitableSets

/-! ## The principle (P) and Lemma 3 -/

/-- The values of `a` form a cofinal subset of `δ` of order type `ω`, in increasing order. -/
def IsCofinalOmega (a : ℕ → Omega1) (δ : Omega1) : Prop :=
  StrictMono a ∧ (∀ n, a n < δ) ∧ ∀ β < δ, ∃ n, β < a n

/-- For every family of pairwise disjoint finite sets `E ξ` with chosen elements `e ξ` there is a
limit ordinal `δ` such that `E ξ ⊆ δ` and `A δ ∩ E ξ = {e ξ}` for infinitely many `ξ`. Here `A δ`
is the set of values of `a δ`. -/
def Guesses (a : Limits → ℕ → Omega1) : Prop :=
  ∀ (E : Omega1 → Finset Omega1) (e : Omega1 → Omega1), Pairwise (Function.onFun Disjoint E) →
    (∀ ξ, e ξ ∈ E ξ) →
      ∃ δ : Limits, {ξ | (∀ x ∈ E ξ, x < δ.1) ∧ range (a δ) ∩ E ξ = {e ξ}}.Infinite

/-- The principle (P). -/
def PrincipleP : Prop :=
  ∃ a : Limits → ℕ → Omega1, (∀ δ, IsCofinalOmega (a δ) δ.1) ∧ Guesses a

/-- The space `X(ω₁, {A δ})` of Lemma 3. -/
abbrev LadderSystemSpace (a : Limits → ℕ → Omega1) : Type := ADSpace fun δ => range (a δ)

theorem finite_range_inter {a : Limits → ℕ → Omega1} (ha : ∀ δ, IsCofinalOmega (a δ) δ.1) :
    Pairwise fun δ δ' : Limits => (range (a δ) ∩ range (a δ')).Finite := by
  have h (δ δ' : Limits) (hlt : δ < δ') : (range (a δ) ∩ range (a δ')).Finite := by
    obtain ⟨n, hn⟩ := (ha δ').2.2 δ.1 hlt
    refine ((finite_Iio n).image (a δ')).subset ?_
    rintro _ ⟨⟨i, hi⟩, ⟨j, rfl⟩⟩
    refine ⟨j, (ha δ').1.lt_iff_lt.1 ?_, rfl⟩
    rw [← hi]
    exact ((ha δ).2.1 i).trans hn
  intro δ δ' hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h δ δ' hlt
  · have := h δ' δ hlt
    rwa [inter_comm] at this

theorem mk_ladderSystemSpace (a : Limits → ℕ → Omega1) : #(LadderSystemSpace a) = ℵ₁ := by
  have h1 : #Limits ≤ ℵ₁ := (mk_set_le _).trans_eq mk_omega1
  change #(Option (Omega1 ⊕ Limits)) = ℵ₁
  rw [mk_option, mk_sum, lift_id, lift_id, mk_omega1, add_eq_left (aleph0_le_aleph 1) h1,
    add_one_eq (aleph0_le_aleph 1)]

theorem not_isThin_ladderSystemSpace {a : Limits → ℕ → Omega1} (hP : Guesses a)
    (S : ℕ → Set (FreeTopAbGroup (LadderSystemSpace a))) : ¬ IsThin S := by
  classical
  intro hS
  let F : FreeTopAbGroup (LadderSystemSpace a) → Set Omega1 := fun s =>
    {α | s.coeff (.iso α) ≠ 0} ∪ Subtype.val '' {δ : Limits | s.coeff (.lim δ) ≠ 0}
  have hF s : (F s).Finite :=
    (s.coeff.support.finite_toSet.preimage ADSpace.iso_injective.injOn |>.subset fun α hα =>
      Finsupp.mem_support_iff.2 hα).union
    ((s.coeff.support.finite_toSet.preimage ADSpace.lim_injective.injOn |>.subset fun α hα =>
      Finsupp.mem_support_iff.2 hα).image _)
  have hlim (δ : Limits) : {s | s ∈ ⋃ n, S n ∧ s.coeff (.lim δ) ≠ 0}.Countable := by
    refine ((lemma_2 hS (ADSpace.isClopen_base (.inr δ)) ⟨_, .inl rfl⟩).2.1.union
      ((countable_range (a δ)).biUnion fun α _ => (countable_coeff_iso hS α).1)).mono ?_
    rintro s ⟨hs, h⟩
    by_cases h1 : ∃ α ∈ range (a δ), s.coeff (.iso α) ≠ 0
    · obtain ⟨α, hα, h1⟩ := h1
      exact .inr (mem_biUnion (x := α) hα ⟨hs, h1⟩)
    · push Not at h1
      refine .inl ⟨hs, ?_⟩
      rw [chi_eq (.inl rfl) fun x hx hne => ?_]
      · exact h
      · rcases hx with rfl | ⟨α, hα, rfl⟩
        · exact (hne rfl).elim
        · exact h1 α hα
  have hFc (α : Omega1) : {s | s ∈ ⋃ n, S n ∧ α ∈ F s}.Countable := by
    by_cases hα : α ∈ Limits
    · refine ((countable_coeff_iso hS α).1.union (hlim ⟨α, hα⟩)).mono ?_
      rintro s ⟨hs, h | ⟨δ, h, rfl⟩⟩
      · exact .inl ⟨hs, h⟩
      · exact .inr ⟨hs, h⟩
    · refine (countable_coeff_iso hS α).1.mono ?_
      rintro s ⟨hs, h | ⟨δ, h, rfl⟩⟩
      · exact ⟨hs, h⟩
      · exact (hα δ.2).elim
  obtain ⟨f, hf⟩ := exists_recursion (V := Omega1 × FreeTopAbGroup (LadderSystemSpace a))
    (R := fun ξ f v => v.2 ∈ ⋃ n, S n ∧ v.2.coeff (.iso v.1) ≠ 0 ∧
      ∀ η < ξ, Disjoint (F (f η).2) (F v.2))
    (fun ξ f g v hfg h => ⟨h.1, h.2.1, fun η hη => hfg η hη ▸ h.2.2 η hη⟩) fun ξ f _ => by
      let Z : Set Omega1 := ⋃ η ∈ Iio ξ, ⋃ α ∈ F (f η).2, ⋃ s ∈ {s | s ∈ ⋃ n, S n ∧ α ∈ F s}, F s
      have hZ : Z.Countable := (countable_Iio ξ).biUnion fun η _ => (hF _).countable.biUnion
        fun α _ => (hFc α).biUnion fun s _ => (hF s).countable
      obtain ⟨e, he⟩ := exists_upper Z hZ
      obtain ⟨s, hs, hse⟩ := (countable_coeff_iso hS e).2
      refine ⟨(e, s), hs, hse, fun η hη => disjoint_left.2 fun α h1 h2 => ?_⟩
      exact lt_irrefl e (he e (mem_biUnion hη (mem_biUnion h1 (mem_biUnion (x := s) ⟨hs, h2⟩
        (.inl hse)))))
  have hdisj : Pairwise (Function.onFun Disjoint fun ξ => F (f ξ).2) := fun ξ η hne => by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hf η).2.2 ξ h
    · exact ((hf ξ).2.2 η h).symm
  have he ξ : (f ξ).1 ∈ F (f ξ).2 := .inl (hf ξ).2.1
  obtain ⟨n, hn⟩ : ∃ n, ¬ {ξ | (f ξ).2 ∈ S n}.Countable := by
    by_contra! h
    refine not_countable_omega1 ((countable_iUnion h).mono fun ξ _ => ?_)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hf ξ).1
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨k⟩ : Nonempty (Omega1 ≃ {ξ | (f ξ).2 ∈ S n}) := by
    refine Cardinal.eq.1 (le_antisymm ?_ (mk_set_le _))
    rw [mk_omega1]
    exact EGHShelahGraphAvoidance.aleph1_le_of_not_countable hn
  have hk : Function.Injective fun ξ => (k ξ : Omega1) := Subtype.val_injective.comp k.injective
  obtain ⟨δ, hδ⟩ := hP (fun ξ => (hF (f (k ξ)).2).toFinset) (fun ξ => (f (k ξ)).1)
    (fun ξ η hne => by
      change Disjoint (hF _).toFinset (hF _).toFinset
      exact Set.Finite.disjoint_toFinset.2 (hdisj fun h => hne (hk h)))
    (fun ξ => (hF _).mem_toFinset.2 (he _))
  have hinj : Function.Injective fun ξ => (f (k ξ)).2 := fun ξ η h => by
    by_contra hne
    have h1 : F (f (k ξ)).2 = F (f (k η)).2 := congrArg F h
    exact (hdisj fun h => hne (hk h)).le_bot ⟨he (k ξ), h1.subset (he (k ξ))⟩
  refine hδ (Finite.of_finite_image (((lemma_2 hS (ADSpace.isClopen_base (.inr δ))
    ⟨_, .inl rfl⟩).1 n).subset ?_) hinj.injOn)
  rintro _ ⟨ξ, ⟨h1, h2⟩, rfl⟩
  simp only [Finite.coe_toFinset, Finite.mem_toFinset] at h1 h2
  have h3 : (f (k ξ)).1 ∈ range (a δ) := (h2 ▸ mem_singleton _ : _ ∈ range (a δ) ∩ _).1
  refine ⟨(k ξ).2, ?_⟩
  change chi _ (f (k ξ)).2 ≠ 0
  rw [chi_eq (.inr ⟨_, h3, rfl⟩) fun x hx hne => ?_]
  · exact (hf (k ξ)).2.1
  by_contra h0
  rcases hx with rfl | ⟨α, hα, rfl⟩
  · exact lt_irrefl _ (h1 δ.1 (.inr ⟨δ, h0, rfl⟩))
  · have : α ∈ range (a δ) ∩ F (f (k ξ)).2 := ⟨hα, .inl h0⟩
    rw [h2] at this
    exact hne (congrArg _ this)

/-- **Lemma 3.** If the sets `A δ` are as in (P), then neither `F(X)` nor `A(X)` has a suitable set
for the compact space `X = X(ω₁, {A δ})`. -/
theorem lemma_3 {a : Limits → ℕ → Omega1} (ha : ∀ δ, IsCofinalOmega (a δ) δ.1) (hP : Guesses a) :
    CompactSpace (LadderSystemSpace a) ∧ T2Space (LadderSystemSpace a) ∧
      #(LadderSystemSpace a) = ℵ₁ ∧
      (¬ ∃ S : Set (FreeTopGroup (LadderSystemSpace a)), IsSuitable S) ∧
        ¬ ∃ S : Set (FreeTopAbGroup (LadderSystemSpace a)), IsSuitable S := by
  have hc : CompactSpace (LadderSystemSpace a) := ADSpace.compactSpace (finite_range_inter ha)
  refine ⟨hc, inferInstance, mk_ladderSystemSpace a, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS⟩ := lemma_1 (.inl h)
    exact not_isThin_ladderSystemSpace hP S hS
  · obtain ⟨S, hS⟩ := lemma_1 (.inr h)
    exact not_isThin_ladderSystemSpace hP S hS

/-! ## Theorem 2 -/

theorem countable_of_CH (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) {X : Type u} (h : #X < 𝔠) :
    Countable X := by
  have h1 : (ℵ₁ : Cardinal.{u}) = 𝔠 := by simpa using congrArg lift.{u} hCH
  rw [← h1, ← succ_aleph0, Order.lt_succ_iff] at h
  exact mk_le_aleph0_iff.1 h

/-- **Theorem 2, first half.** Under the continuum hypothesis `F(X)` and `A(X)` have suitable sets
for every compact Hausdorff space `X` of cardinality less than `𝔠`. -/
theorem theorem_2_yes (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (h : #X < 𝔠) :
    (∃ S : Set (FreeTopGroup X), IsSuitable S) ∧ ∃ S : Set (FreeTopAbGroup X), IsSuitable S := by
  have := countable_of_CH hCH h
  have h1 : Countable (FreeTopGroup X) := inferInstanceAs (Countable (FreeGroup X))
  have h2 : Countable (FreeTopAbGroup X) := (FreeTopAbGroup.ofFree_surjective X).countable
  exact ⟨BohrSuitableSets.exists_isSuitable_of_countable,
    BohrSuitableSets.exists_isSuitable_of_countable⟩

/-- **Theorem 2, second half.** The principle (P) gives a compact Hausdorff space of cardinality
`ℵ₁` for which neither `F(X)` nor `A(X)` has a suitable set. -/
theorem theorem_2_no (hP : PrincipleP) : ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T2Space X ∧ #X = ℵ₁ ∧ (¬ ∃ S : Set (FreeTopGroup X), IsSuitable S) ∧
      ¬ ∃ S : Set (FreeTopAbGroup X), IsSuitable S := by
  obtain ⟨a, ha, hP⟩ := hP
  exact ⟨LadderSystemSpace a, inferInstance, lemma_3 ha hP⟩

/-- If (P) holds and the continuum hypothesis fails, the answer to the second question of
Problem 4.1 is no. -/
theorem problem_4_1_second_false (hP : PrincipleP) (hc : (ℵ₁ : Cardinal.{0}) < 𝔠) :
    ¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X], #X < 𝔠 →
      ∃ S : Set (FreeTopGroup X), IsSuitable S := by
  intro h
  obtain ⟨X, _, h1, h2, h3, h4, -⟩ := theorem_2_no hP
  exact h4 (h X (h3 ▸ hc))

/-! ## Groups of small cardinality -/

/-- Under the continuum hypothesis every Hausdorff group of cardinality less than `𝔠` has a
suitable set. -/
theorem small_groups_yes (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (h : #G < 𝔠) :
    ∃ S : Set G, IsSuitable S := by
  have := countable_of_CH hCH h
  exact BohrSuitableSets.exists_isSuitable_of_countable

/-- Under (P) there is a σ-compact Hausdorff group of cardinality `ℵ₁` without a suitable set. -/
theorem small_groups_no (hP : PrincipleP) : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : IsTopologicalGroup G), T2Space G ∧ SigmaCompactSpace G ∧ #G = ℵ₁ ∧
      ¬ ∃ S : Set G, IsSuitable S := by
  obtain ⟨X, _, h1, h2, h3, h4, -⟩ := theorem_2_no hP
  refine ⟨FreeTopGroup X, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨words .of, isCompact_words FreeTopGroup.continuous_of,
      iUnion_words (FreeTopGroup.closure_range_of X)⟩⟩, ?_, h4⟩
  have : Infinite X := infinite_iff.2 (h3 ▸ aleph0_le_aleph 1)
  have : Nonempty X := inferInstance
  change #(FreeGroup X) = ℵ₁
  rw [mk_freeGroup, h3, max_eq_left (aleph0_le_aleph 1)]

/-! ## The parts of Lemma 4 without forcing -/

/-- The countable limits of limit ordinals. -/
def LimitsOfLimits : Set Omega1 := {δ | δ ∈ Limits ∧ ∀ β < δ, ∃ γ ∈ Limits, β < γ ∧ γ < δ}

/-- The first two conditions on `δ` in the proof of Lemma 4 hold for arbitrarily large `δ`. The set
`C ξ` stands for the set of indices of the Cohen reals in a name for `(E ξ, e ξ)`. -/
theorem exists_delta (E : Omega1 → Finset Omega1) (hE : Pairwise (Function.onFun Disjoint E))
    (C : Omega1 → Set Omega1) (hC : ∀ ξ, (C ξ).Countable) (x : Omega1) :
    ∃ δ ∈ LimitsOfLimits, x < δ ∧ (∀ ξ < δ, (∀ y ∈ E ξ, y < δ) ∧ C ξ ⊆ Iio δ) ∧
      ∀ ζ < δ, ∃ ζ' < δ, ∀ ξ, ζ' ≤ ξ → ∀ y ∈ E ξ, ζ ≤ y := by
  choose l hl hl' _ using fun β => exists_closure_point id β
  choose p hp using fun ξ => exists_upper (E ξ ∪ C ξ) ((E ξ).countable_toSet.union (hC ξ))
  have hz (ζ : Omega1) : ∃ ζ', ∀ ξ, ζ' ≤ ξ → ∀ y ∈ E ξ, ζ ≤ y := by
    have h1 : (⋃ y ∈ Iio ζ, {ξ | y ∈ E ξ}).Countable := (countable_Iio ζ).biUnion fun y _ =>
      Set.Subsingleton.countable fun ξ hξ η hη => by
        by_contra hne
        exact Finset.disjoint_left.1 (hE hne) hξ hη
    obtain ⟨ζ', h2⟩ := exists_upper _ h1
    refine ⟨ζ', fun ξ hξ y hy => ?_⟩
    by_contra h
    exact (h2 ξ (mem_biUnion (x := y) (not_le.1 h) hy)).not_ge hξ
  choose z hz using hz
  obtain ⟨δ, hδ, hxδ, h⟩ := exists_closure_point (fun β => max (l β) (max (p β) (z β))) x
  have h1 β (hβ : β < δ) : l β < δ ∧ p β < δ ∧ z β < δ := by simpa using h β hβ
  refine ⟨δ, ⟨hδ, fun β hβ => ⟨l β, hl β, hl' β, (h1 β hβ).1⟩⟩, hxδ, fun ξ hξ => ⟨?_, ?_⟩,
    fun ζ hζ => ⟨z ζ, (h1 ζ hζ).2.2, hz ζ⟩⟩
  · exact fun y hy => (hp ξ y (.inl hy)).trans (h1 ξ hξ).2.1
  · exact fun y hy => (hp ξ y (.inr hy)).trans (h1 ξ hξ).2.1

/-- Ordinals `0 = d 0 < d 1 < ⋯` with supremum `δ` such that all intervals `[d k, d (k + 1))` are
infinite, with an enumeration of each interval in type `ω`. -/
structure Blocks (δ : Omega1) where
  /-- The endpoints. -/
  d : ℕ → Omega1
  /-- The enumerations. -/
  en : ℕ → ℕ → Omega1
  zero_le : ∀ β, d 0 ≤ β
  lt_top : ∀ k, d k < δ
  cofinal : ∀ β < δ, ∃ k, β < d k
  en_injective : ∀ k, Function.Injective (en k)
  range_en : ∀ k, range (en k) = Ico (d k) (d (k + 1))

/-- An increasing cofinal sequence of type `ω` whose consecutive terms are in a given relation. -/
theorem exists_sequence {δ : Omega1} {P : Omega1 → Omega1 → Prop}
    (hP : ∀ β < δ, ∀ β' < δ, ∃ γ < δ, β < γ ∧ β' < γ ∧ P β γ) {x : Omega1} (hx : x < δ) :
    ∃ d : ℕ → Omega1, d 0 = x ∧ IsCofinalOmega d δ ∧ ∀ k, P (d k) (d (k + 1)) := by
  obtain ⟨e, he⟩ := (countable_Iio δ).exists_eq_range ⟨x, hx⟩
  have heδ n : e n < δ := by
    have : e n ∈ Iio δ := he ▸ mem_range_self n
    exact this
  choose g hg hg1 hg2 hgP using fun (β : Iio δ) n => hP β β.2 (e n) (heδ n)
  let d : ℕ → Iio δ := fun n => Nat.rec ⟨x, hx⟩ (fun n β => ⟨g β n, hg β n⟩) n
  let D : ℕ → Omega1 := fun n => (d n).1
  refine ⟨D, rfl, ⟨strictMono_nat_of_lt_succ fun n => hg1 (d n) n, fun n => (d n).2,
    fun β hβ => ?_⟩, fun n => hgP (d n) n⟩
  obtain ⟨n, rfl⟩ : β ∈ range e := he ▸ hβ
  exact ⟨n + 1, hg2 (d n) n⟩

theorem exists_isCofinalOmega (δ : Limits) : ∃ a, IsCofinalOmega a δ.1 := by
  obtain ⟨x, hx⟩ := exists_lt_of_mem_limits δ.2
  obtain ⟨d, -, h, -⟩ := exists_sequence (P := fun _ _ => True) (fun β hβ β' hβ' => by
    obtain ⟨γ, h1, h2⟩ := exists_between_of_mem_limits δ.2 (max_lt hβ hβ')
    exact ⟨γ, h2, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1, trivial⟩) hx
  exact ⟨d, h⟩

theorem infinite_Ico_of_mem_limits {β γ : Omega1} (hγ : γ ∈ Limits) (h : β < γ) :
    (Ico β γ).Infinite := fun hf => by
  obtain ⟨m, hm, hmax⟩ := hf.exists_maximal ⟨β, le_rfl, h⟩
  obtain ⟨x, h1, h2⟩ := exists_between_of_mem_limits hγ hm.2
  exact h1.not_ge (hmax ⟨hm.1.trans h1.le, h2⟩ h1.le)

/-- Such ordinals and enumerations exist for every limit `δ` of limit ordinals. -/
theorem nonempty_blocks {δ : Omega1} (hδ : δ ∈ LimitsOfLimits) : Nonempty (Blocks δ) := by
  obtain ⟨x, -, hx⟩ := (wellFounded_lt (α := Omega1)).has_min univ
    ⟨(Infinite.natEmbedding Omega1) 0, mem_univ _⟩
  have hx β : x ≤ β := not_lt.1 (hx β (mem_univ β))
  obtain ⟨y, hy⟩ := exists_lt_of_mem_limits hδ.1
  obtain ⟨d, h0, ⟨h1, h2, h3⟩, h4⟩ := exists_sequence (δ := δ) (x := x)
    (P := fun β γ => (Ico β γ).Infinite) (fun β hβ β' hβ' => by
      obtain ⟨γ, hγ, h1, h2⟩ := hδ.2 _ (max_lt hβ hβ')
      have h3 := (le_max_left β β').trans_lt h1
      exact ⟨γ, h2, h3, (le_max_right _ _).trans_lt h1, infinite_Ico_of_mem_limits hγ h3⟩)
    ((hx y).trans_lt hy)
  have h5 k : ∃ g : ℕ → Omega1, Function.Injective g ∧ range g = Ico (d k) (d (k + 1)) := by
    have : Infinite (Ico (d k) (d (k + 1))) := (h4 k).to_subtype
    have : Countable (Ico (d k) (d (k + 1))) :=
      (countable_Iio (d (k + 1))).mono fun z hz => hz.2
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ico (d k) (d (k + 1)))
    refine ⟨fun n => e n, Subtype.val_injective.comp e.injective, ?_⟩
    rw [show (fun n => (e n : Omega1)) = Subtype.val ∘ e from rfl, range_comp, e.range_eq_univ,
      image_univ, Subtype.range_coe]
  choose g hg hg' using h5
  exact ⟨⟨d, g, fun β => h0 ▸ hx β, h2, h3, hg, hg'⟩⟩

namespace Blocks

variable {δ : Omega1} (B : Blocks δ)

/-- The element `a k` of `[d k, d (k + 1))` with number `r k`. -/
def seq (r : ℕ → ℕ) (k : ℕ) : Omega1 := B.en k (r k)

theorem seq_mem (r : ℕ → ℕ) (k : ℕ) : B.seq r k ∈ Ico (B.d k) (B.d (k + 1)) :=
  B.range_en k ▸ mem_range_self _

theorem monotone_d : Monotone B.d := monotone_nat_of_le_succ fun k =>
  (B.seq_mem 0 k).1.trans (B.seq_mem 0 k).2.le

theorem isCofinalOmega_seq (r : ℕ → ℕ) : IsCofinalOmega (B.seq r) δ := by
  refine ⟨strictMono_nat_of_lt_succ fun k => (B.seq_mem r k).2.trans_le (B.seq_mem r (k + 1)).1,
    fun k => (B.seq_mem r k).2.trans (B.lt_top _), fun β hβ => ?_⟩
  obtain ⟨k, hk⟩ := B.cofinal β hβ
  exact ⟨k, hk.trans_le (B.seq_mem r k).1⟩

/-- The functions `r` for which `A ∩ E ξ = {e ξ}` holds for infinitely many `ξ < δ`, where `A` is
the set of all `a k`. -/
def guessing (E : Omega1 → Finset Omega1) (e : Omega1 → Omega1) : Set (ℕ → ℕ) :=
  {r | {ξ | ξ < δ ∧ range (B.seq r) ∩ E ξ = {e ξ}}.Infinite}

theorem isOpen_guess (F : Finset Omega1) (hF : ∀ y ∈ F, y < δ) (y : Omega1) :
    IsOpen {r | range (B.seq r) ∩ F = {y}} := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ F, y < B.d m := by
    choose k hk using fun y : F => B.cofinal y (hF y y.2)
    obtain ⟨m, hm⟩ := (finite_range k).bddAbove
    exact ⟨m, fun y hy => (hk ⟨y, hy⟩).trans_le (B.monotone_d (hm ⟨_, rfl⟩))⟩
  have key (r : ℕ → ℕ) : range (B.seq r) ∩ F = B.seq r '' Iio m ∩ F := by
    refine subset_antisymm ?_ (inter_subset_inter_left _ (image_subset_range _ _))
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨⟨k, ?_, rfl⟩, hk⟩
    by_contra h
    exact (hm _ hk).not_ge ((B.monotone_d (not_lt.1 h)).trans (B.seq_mem r k).1)
  rw [isOpen_iff_mem_nhds]
  intro r hr
  have h1 : ∀ᶠ r' in 𝓝 r, ∀ k ∈ Iio m, r' k = r k :=
    (eventually_all_finite (finite_Iio m)).2 fun k _ =>
      (continuous_apply k).continuousAt.eventually_mem ((isOpen_discrete {r k}).mem_nhds rfl)
  filter_upwards [h1] with r' h2
  change range (B.seq r) ∩ F = {y} at hr
  rw [key] at hr ⊢
  rw [← hr]
  congr 1
  exact image_congr fun k hk => congrArg (B.en k) (h2 k hk)

/-- **The density argument in the proof of Lemma 4.** Suppose that `δ` satisfies the conditions of
`exists_delta`. The functions `r` for which `A ∩ E ξ = {e ξ}` holds for infinitely many `ξ < δ` form
a comeager set. So a Cohen real over a model that contains `E` and `e` below `δ` is in this set. -/
theorem guessing_mem_residual (hδ : δ ∈ Limits) (E : Omega1 → Finset Omega1) (e : Omega1 → Omega1)
    (he : ∀ ξ, e ξ ∈ E ξ) (h1 : ∀ ξ < δ, ∀ y ∈ E ξ, y < δ)
    (h2 : ∀ ζ < δ, ∃ ζ' < δ, ∀ ξ, ζ' ≤ ξ → ∀ y ∈ E ξ, ζ ≤ y) :
    B.guessing E e ∈ residual (ℕ → ℕ) := by
  classical
  have : Countable (Iio δ) := countable_Iio δ
  let O : Finset (Iio δ) → Set (ℕ → ℕ) := fun Z =>
    ⋃ ξ ∈ {ξ : Iio δ | ξ ∉ Z}, {r | range (B.seq r) ∩ E ξ = {e ξ}}
  have hO Z : O Z ∈ residual (ℕ → ℕ) := by
    refine residual_of_dense_open (isOpen_biUnion fun ξ _ => B.isOpen_guess _ (h1 ξ ξ.2) _) ?_
    refine dense_iff_inter_open.2 fun U hU ⟨r₀, hr₀⟩ => ?_
    obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU r₀ hr₀
    obtain ⟨k, hk⟩ : ∃ k, ∀ i ∈ I, i < k := ⟨I.sup id + 1, fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    obtain ⟨ζ', hζ', h3⟩ := h2 (B.d k) (B.lt_top k)
    obtain ⟨ξ, ⟨h4, hξδ⟩, hξZ⟩ := ((infinite_Ico_of_mem_limits hδ hζ').sdiff
      (Z.finite_toSet.image Subtype.val)).nonempty
    have hE := h3 ξ h4
    have hex : ∃ n, e ξ < B.d n := B.cofinal _ (h1 ξ hξδ _ (he ξ))
    obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      have := Nat.find_spec hex
      rw [h] at this
      exact this.not_ge (B.zero_le _)
    have hle : B.d l ≤ e ξ := not_lt.1 (Nat.find_min hex (by omega))
    have hlt : e ξ < B.d (l + 1) := hl ▸ Nat.find_spec hex
    have hv (j : ℕ) : ∃ v, (j = l → B.en j v = e ξ) ∧ (j ≠ l → B.en j v ∉ E ξ) := by
      by_cases hj : j = l
      · subst hj
        obtain ⟨v, hv⟩ : e ξ ∈ range (B.en j) := B.range_en j ▸ ⟨hle, hlt⟩
        exact ⟨v, fun _ => hv, fun h => (h rfl).elim⟩
      · obtain ⟨_, ⟨v, rfl⟩, hv⟩ := ((infinite_range_of_injective (B.en_injective j)).sdiff
          (E ξ).finite_toSet).nonempty
        exact ⟨v, fun h => (hj h).elim, fun _ => hv⟩
    choose v hv1 hv2 using hv
    let r : ℕ → ℕ := fun j => if j < k then r₀ j else v j
    refine ⟨r, hIU fun i hi => ?_, mem_biUnion (x := ⟨ξ, hξδ⟩) (fun h => hξZ ⟨_, h, rfl⟩) ?_⟩
    · have : r i = r₀ i := ite_eq_left (hk i hi)
      rw [this]
      exact (hu i hi).2
    · have hsmall j (hj : j < k) : B.seq r j ∉ E ξ := fun h =>
        ((B.seq_mem r j).2.trans_le (B.monotone_d hj)).not_ge (hE _ h)
      have hbig j (hj : ¬ j < k) : B.seq r j = B.en j (v j) :=
        congrArg (B.en j) (ite_eq_right hj)
      have hkl : ¬ l < k := fun h => (hlt.trans_le (B.monotone_d h)).not_ge (hE _ (he ξ))
      ext y
      constructor
      · rintro ⟨⟨j, rfl⟩, hy⟩
        by_cases hj : j < k
        · exact (hsmall j hj hy).elim
        · rw [hbig j hj] at hy ⊢
          by_cases hjl : j = l
          · exact hv1 j hjl
          · exact (hv2 j hjl hy).elim
      · rintro rfl
        exact ⟨⟨l, (hbig l hkl).trans (hv1 l rfl)⟩, he ξ⟩
  refine mem_of_superset (countable_iInter_mem.2 hO) fun r hr => ?_
  intro hf
  let Z : Finset (Iio δ) := (hf.preimage Subtype.val_injective.injOn).toFinset
  obtain ⟨ξ, hξ, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hr Z)
  exact hξ ((Finite.mem_toFinset _).2 ⟨ξ.2, h⟩)

end Blocks

/-- **The conclusion of Lemma 4.** For each limit `δ` of limit ordinals fix ordinals `d k` and
enumerations as above. Let `r δ : ℕ → ℕ` be functions such that for every family `(E ξ, e ξ)` as in
(P) there are countable sets `C ξ` with the following property: if `δ` satisfies the conditions of
`exists_delta`, then `r δ` is in the comeager set of `Blocks.guessing_mem_residual`. Then (P) holds.

If the functions `r δ` are Cohen reals added to a ground model, `C ξ` is the set of indices in a
name for `(E ξ, e ξ)`. That Cohen reals have the property is a statement about forcing and is not
proved here. -/
theorem principleP_of_generic (B : ∀ δ ∈ LimitsOfLimits, Blocks δ) (r : Omega1 → ℕ → ℕ)
    (hr : ∀ (E : Omega1 → Finset Omega1) (e : Omega1 → Omega1),
      Pairwise (Function.onFun Disjoint E) → (∀ ξ, e ξ ∈ E ξ) →
      ∃ C : Omega1 → Set Omega1, (∀ ξ, (C ξ).Countable) ∧ ∀ (δ : Omega1) (hδ : δ ∈ LimitsOfLimits),
        (∀ ξ < δ, (∀ y ∈ E ξ, y < δ) ∧ C ξ ⊆ Iio δ) →
        (∀ ζ < δ, ∃ ζ' < δ, ∀ ξ, ζ' ≤ ξ → ∀ y ∈ E ξ, ζ ≤ y) →
        (B δ hδ).guessing E e ∈ residual (ℕ → ℕ) → r δ ∈ (B δ hδ).guessing E e) :
    PrincipleP := by
  classical
  choose a₀ ha₀ using exists_isCofinalOmega
  let a : Limits → ℕ → Omega1 := fun δ =>
    if h : δ.1 ∈ LimitsOfLimits then (B δ.1 h).seq (r δ.1) else a₀ δ
  have ha δ (h : δ.1 ∈ LimitsOfLimits) : a δ = (B δ.1 h).seq (r δ.1) := dite_eq_left h
  refine ⟨a, fun δ => ?_, fun E e hE he => ?_⟩
  · by_cases h : δ.1 ∈ LimitsOfLimits
    · rw [ha δ h]
      exact (B δ.1 h).isCofinalOmega_seq _
    · rw [show a δ = a₀ δ from dite_eq_right h]
      exact ha₀ δ
  · obtain ⟨C, hC, h⟩ := hr E e hE he
    obtain ⟨x⟩ : Nonempty Omega1 := inferInstance
    obtain ⟨δ, hδ, -, h1, h2⟩ := exists_delta E hE C hC x
    have h3 := h δ hδ h1 h2
      ((B δ hδ).guessing_mem_residual hδ.1 E e he (fun ξ hξ => (h1 ξ hξ).1) h2)
    refine ⟨⟨δ, hδ.1⟩, h3.mono fun ξ hξ => ⟨(h1 ξ hξ.1).1, ?_⟩⟩
    rw [ha ⟨δ, hδ.1⟩ hδ]
    exact hξ.2

end FreeGroupsSuitableSets
