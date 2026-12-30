import Conjectures.NonElementaryGroupWithoutUrs.PadicGroup
import Conjectures.NonElementaryGroupWithoutUrs.RemarkThree
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A non-elementary group without nontrivial uniformly recurrent subgroups

The file formalizes `results/non-elementary-group-without-urs/PROOF.md`.  All groups called t.d.l.c.s.c. are
totally disconnected, locally compact, second countable and Hausdorff (`TDLCSC`).  The space of closed
subgroups of `G` is `ClosedSubgroup G` with the Chabauty topology, a uniformly recurrent subgroup is a minimal
nonempty closed conjugation-invariant subset of it (`IsURS`), `botC G` and `topC G` are the points `{1}` and
`G`, and `Elementary` is the class of elementary groups of Wesolek.

* `main_theorem` is the Theorem with its addition: for every prime `p ≥ 5` there is a topologically simple
  t.d.l.c.s.c. group `S` that is not elementary, whose uniformly recurrent subgroups are exactly `{1}` and
  `{S}`, and that has a closed subgroup with quotient `SL₂(ℚ_p)`.
* `problem_9_5` is the negative answer to the question in Problem 9.5 of Caprace and Monod.
* `remark_4` is the general form with other starting groups.

The other statements of the written proof are `lemma_1`, `lemma_2`, `statement_6`,
`proposition_3` and `remark_3`.  Remark 2 is part of `main_theorem` and `remark_4`.
-/

namespace NonElementaryGroupWithoutUrs

open Topology AmenableNonElementaryGroup
open scoped MatrixGroups

universe u

/-- **Remark 4.** Let `P` be a t.d.l.c.s.c. group that is topologically perfect, has no proper closed subgroup
of finite index and has compact open subgroups `U ≤ K` as in Lemma 2 (b).  Then there is a topologically
simple t.d.l.c.s.c. group `S` whose uniformly recurrent subgroups are exactly `{1}` and `{S}`.  It is not
compactly generated, it has a closed subgroup with quotient `P`, and it is not elementary if `P` is not
elementary. -/
theorem remark_4 {P : Type u} [Group P] [TopologicalSpace P] [TDLCSC P] {U K : Subgroup P}
    (h : StartPair U K) :
    ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (_ : TDLCSC S), TopologicallySimple S ∧
      (∀ 𝒳 : Set (ClosedSubgroup S), IsURS 𝒳 ↔ 𝒳 = {botC S} ∨ 𝒳 = {topC S}) ∧
      ¬ CG S ∧
      (∃ (C : Subgroup S) (q : C →* P), IsClosed (C : Set S) ∧ IsOpenQuotientMap q) ∧
      (¬ Elementary P → ¬ Elementary S) := by
  obtain ⟨S, _, _, _, h1, h2, h3, C, q, hC, hq⟩ := exists_group h
  exact ⟨S, _, _, ‹_›, h1, h2, fun ⟨C, hC, hC'⟩ => h3 C hC hC', ⟨C, q, hC, hq⟩,
    fun hP => not_elementary_of_quotient hP hC q hq⟩

/-- **Theorem.** For every prime `p ≥ 5` there is a topologically simple t.d.l.c.s.c. group `S` that is not
elementary and whose uniformly recurrent subgroups are exactly `{1}` and `{S}`.  It has a closed subgroup with
quotient `SL₂(ℚ_p)`, and it is not compactly generated. -/
theorem main_theorem (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : TDLCSC S), TopologicallySimple S ∧
      ¬ Elementary S ∧
      (∀ 𝒳 : Set (ClosedSubgroup S), IsURS 𝒳 ↔ 𝒳 = {botC S} ∨ 𝒳 = {topC S}) ∧
      (∃ (C : Subgroup S) (q : C →* SL(2, ℚ_[p])), IsClosed (C : Set S) ∧ IsOpenQuotientMap q) ∧
      ¬ CG S := by
  obtain ⟨S, _, _, _, h1, h2, h3, h4, h5⟩ := remark_4 (PadicGroup.startPair hp)
  exact ⟨S, _, _, ‹_›, h1, h5 PadicGroup.not_elementary, h2, h4, h3⟩

/-- **The question in Problem 9.5 of Caprace and Monod has a negative answer.**  A t.d.l.c.s.c. group without
uniformly recurrent subgroups other than `{1}` and `{G}` is not always elementary. -/
theorem problem_9_5 : ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [TDLCSC G],
    (∀ 𝒳 : Set (ClosedSubgroup G), IsURS 𝒳 → 𝒳 = {botC G} ∨ 𝒳 = {topC G}) → Elementary G := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨S, _, _, _, -, h1, h2, -⟩ := main_theorem 5 le_rfl
  exact h1 (h S fun 𝒳 => (h2 𝒳).1)

open Topology Set SimpleElementaryGroupsRank SimpleElementaryGroupsRank.NN
open AmenableNonElementaryGroup hiding map_mul

universe v

/-- `PropF` implies property (F) for compact spaces `Y` in every universe. -/
theorem PropF.smul_eq {A : Type u} [Group A] [TopologicalSpace A] (hA : PropF A) {Y : Type v}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction A Y] [ContinuousSMul A Y]
    (V : Subgroup A) (hV : IsOpen (V : Set A)) (hVc : IsCompact (V : Set A))
    (hf : Finite (MulAction.orbitRel.Quotient V Y)) (a : A) (y : Y) : a • y = y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (MulAction.orbitRel.Quotient V Y)
  let f : Fin n × V → Y := fun p => p.2 • (e.symm p.1).out
  have hfs : Function.Surjective f := fun y => by
    have h : MulAction.orbitRel V Y y (Quotient.mk'' y : MulAction.orbitRel.Quotient V Y).out :=
      Quotient.exact' (Quotient.out_eq' _).symm
    obtain ⟨v, hv⟩ := h
    exact ⟨(e (Quotient.mk'' y), v), by simpa [f] using hv⟩
  -- a copy of `Y` in the universe of `A`
  let Y' : Type u := Quotient (Setoid.ker f)
  let i : Y' ≃ Y := Setoid.quotientKerEquivOfSurjective f hfs
  let _ : TopologicalSpace Y' := .induced i inferInstance
  let j : Y' ≃ₜ Y := i.toHomeomorphOfIsInducing ⟨rfl⟩
  let _ : MulAction A Y' := i.mulAction A
  have hj : ∀ (a : A) (z : Y'), j (a • z) = a • j z := fun a z => i.apply_symm_apply _
  have : CompactSpace Y' := j.symm.compactSpace
  have : T2Space Y' := j.symm.t2Space
  have : Nonempty Y' := ⟨j.symm y⟩
  have : ContinuousSMul A Y' := ⟨by
    rw [← j.comp_continuous_iff]
    have : (j ∘ fun p : A × Y' => p.1 • p.2) = fun p => p.1 • j p.2 := funext fun p => hj _ _
    rw [this]
    exact continuous_fst.smul (j.continuous.comp continuous_snd)⟩
  have hfin : Finite (MulAction.orbitRel.Quotient V Y') := by
    refine Finite.of_injective (β := MulAction.orbitRel.Quotient V Y)
      (Quotient.map' j fun b c ⟨v, hv⟩ => ⟨v, by rw [← hv]; exact (hj v c).symm⟩) ?_
    rintro ⟨b⟩ ⟨c⟩ h
    obtain ⟨v, hv⟩ := Quotient.exact' h
    exact Quotient.sound' ⟨v, j.injective ((hj v c).trans hv)⟩
  have h := congrArg j (hA Y' V hV hVc hfin a (j.symm y))
  rwa [hj, j.apply_symm_apply] at h

local instance : TopologicalSpace thompsonQ := ⊥

local instance : DiscreteTopology thompsonQ := ⟨rfl⟩

/-- **Statement (6)** in the form of the written proof: the group `H'` has property (F), and `H' = N Q`
with `W ≤ N`, where `N` lies in every nontrivial closed normal subgroup, and the group `Q` is infinite and
simple, normalises `W` and satisfies `Q ∩ W = 1`. -/
theorem statement_6 {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {D : Base H} [D.CompactOpen]
    (hp : TopPerfect H) (h : PropF H ∨ ∃ K, CondB D K) :
    PropF (HH D tauQ) ∧
      ∃ N Q : Subgroup (HH D tauQ), IsSimpleGroup Q ∧ Infinite Q ∧
        (∀ q ∈ Q, ∀ w, w ∈ WW D tauQ ↔ q * w * q⁻¹ ∈ WW D tauQ) ∧ Q ⊓ WW D tauQ = ⊥ ∧
        (∀ R : Subgroup (HH D tauQ), R.Normal → IsClosed (R : Set (HH D tauQ)) → R ≠ ⊥ → N ≤ R) ∧
        WW D tauQ ≤ N ∧ ∀ x, ∃ n ∈ N, ∃ q ∈ Q, x = n * q := by
  have hL := layer_next (D := D) goodShift_tauQ hp
  let e := MonoidHom.ofInjective (SemidirectProduct.inr_injective (φ := (shN (D := D)).comp tauQ))
  have := goodShift_tauQ.infinite
  refine ⟨lemma_2 goodShift_tauQ h, _, _, e.symm.isSimpleGroup, .of_injective e e.injective,
    fun q hq w => ⟨hL.conj_mem q hq w, fun hw => ?_⟩, ?_, hL.le_normal, hL.le, fun x =>
      ⟨_, ⟨x.left, rfl⟩, _, ⟨x.right, rfl⟩, (SemidirectProduct.inl_left_mul_inr_right x).symm⟩⟩
  · have h1 : q⁻¹ * (q * w * q⁻¹) * q⁻¹⁻¹ ∈ WW D tauQ := hL.conj_mem q⁻¹ (inv_mem hq) _ hw
    rwa [show q⁻¹ * (q * w * q⁻¹) * q⁻¹⁻¹ = w by group] at h1
  · exact eq_bot_iff.2 fun q hq => hL.eq_one q hq.1 hq.2

/-- For a locally compact second countable group `G` the space `Sub(G)` is second countable. -/
instance secondCountable_sub {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] : SecondCountableTopology (ClosedSubgroup G) := by
  let B := TopologicalSpace.countableBasis G
  have hB := TopologicalSpace.isBasis_countableBasis G
  let 𝒮 : Set (Set (ClosedSubgroup G)) :=
    (fun V => {X : ClosedSubgroup G | ∀ x ∈ X, x ∉ closure V}) '' {V ∈ B | IsCompact (closure V)} ∪
      (fun V => {X : ClosedSubgroup G | ∃ x ∈ X, x ∈ V}) '' B
  have h𝒮 : 𝒮.Countable := (((TopologicalSpace.countable_countableBasis G).mono (sep_subset _ _)).image _).union
    ((TopologicalSpace.countable_countableBasis G).image _)
  refine ⟨𝒮, h𝒮, le_antisymm (le_generateFrom ?_) (le_generateFrom ?_)⟩
  · rintro _ (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)
    exacts [isOpen_avoid hV.2, isOpen_meet (hB.isOpen hV)]
  · rintro _ (⟨P, hP, rfl⟩ | ⟨V, hV, rfl⟩)
    · refine (@isOpen_iff_forall_mem_open _ (.generateFrom 𝒮) _).2 fun X hX => ?_
      have h1 : ∀ x ∈ P, ∃ V ∈ B, x ∈ V ∧ IsCompact (closure V) ∧ ∀ y ∈ X, y ∉ closure V := by
        intro x hx
        obtain ⟨K, hK, hxK, hKX⟩ := exists_compact_subset X.isClosed'.isOpen_compl fun h => hX x h hx
        obtain ⟨V, hV, hxV, hVK⟩ := hB.exists_subset_of_mem_open hxK isOpen_interior
        have h2 : closure V ⊆ K := closure_minimal (hVK.trans interior_subset) hK.isClosed
        exact ⟨V, hV, hxV, hK.of_isClosed_subset isClosed_closure h2, fun y hy h => hKX (h2 h) hy⟩
      choose! V hV hxV hVc hVX using h1
      obtain ⟨F, hF, hPF⟩ := hP.elim_nhds_subcover V fun x hx => (hB.isOpen (hV x hx)).mem_nhds (hxV x hx)
      refine ⟨⋂ x ∈ F, {Y | ∀ y ∈ Y, y ∉ closure (V x)}, fun Y hY y hy hyP => ?_, ?_, ?_⟩
      · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hPF hyP)
        exact mem_iInter₂.1 hY x hx y hy (subset_closure hyx)
      · exact @isOpen_biInter_finset _ _ (.generateFrom 𝒮) _ _ fun x hx =>
          .basic _ (.inl ⟨V x, ⟨hV x (hF x hx), hVc x (hF x hx)⟩, rfl⟩)
      · exact mem_iInter₂.2 fun x hx => hVX x (hF x hx)
    · obtain ⟨T, hT, rfl⟩ := hB.open_eq_sUnion hV
      have h1 : {X : ClosedSubgroup G | ∃ x ∈ X, x ∈ ⋃₀ T} = ⋃ V ∈ T, {X | ∃ x ∈ X, x ∈ V} := by
        ext X
        simp only [mem_ofPred_eq, mem_sUnion, mem_iUnion, exists_prop]
        exact ⟨fun ⟨x, hx, V, hV, hxV⟩ => ⟨V, hV, x, hx, hxV⟩,
          fun ⟨V, hV, x, hx, hxV⟩ => ⟨x, hx, V, hV, hxV⟩⟩
      rw [h1]
      exact @isOpen_biUnion _ _ (.generateFrom 𝒮) _ _ fun V hV => .basic _ (.inr ⟨V, hT hV, rfl⟩)

/-- For a t.d.l.c.s.c. group `G` the space `Sub(G)` is metrisable. -/
theorem metrizableSpace_sub {G : Type u} [Group G] [TopologicalSpace G] [TDLCSC G] :
    TopologicalSpace.MetrizableSpace (ClosedSubgroup G) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

end NonElementaryGroupWithoutUrs
