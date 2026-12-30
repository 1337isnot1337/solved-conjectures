import Conjectures.ElementarySelfChiefFactor.Levels
import Conjectures.ElementarySelfChiefFactor.QuasiDiscrete
import Conjectures.ElementarySelfChiefFactor.SelfSimilarTopology
import Conjectures.ElementarySelfChiefFactor.Stacking
import Conjectures.SimpleElementaryGroupsRank

/-!
# An elementary group that is a chief factor of itself

This file proves the Theorem of the written result on Question 8.25 of Reid and Wesolek, *Dense normal subgroups and
chief factors in locally compact groups*, and its remarks.

* `exists_self_chief_factor`: there is a topologically characteristically simple elementary group `P` of rank greater
  than `ω + 1` that is not of semisimple type and has a robust non-abelian chief factor isomorphic to `P`.
* `question_8_25`: the process of Question 8.25 can run for ever, also when it starts with an elementary group.
* `exists_of_admissible`: the construction for an arbitrary admissible group `B`, which embeds in `P` as a closed
  subgroup.  The group `P` is of stacking type.
* `remark_2`: the process of passing to discrete residuals of compactly generated open subgroups stops.
* `exists_self_chief_factor_rank`, `exists_self_chief_factor_omega_pow`: such groups `P` exist with rank at least
  any given countable ordinal, in particular with rank at least `ω ^ n + 2`.

No published theorem is a hypothesis.  The class `Elementary` and the rank `xi` come from the module
`AmenableNonElementaryGroup`, and `SimpleElementaryGroupsRank.elementary_iff_wesolek` compares the class with
Wesolek's definition.
-/

namespace ElementarySelfChiefFactor

open Set Topology SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul
open scoped Ordinal

universe u

section Factor

variable {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {Λ : Type} [LinearOrder Λ] [Countable Λ]
  [NoMinOrder Λ] [Nonempty Λ] {D : Base H} [D.CompactOpen]

/-- The Theorem and Remark 1 for the wreath power `G` of `H`, without the statements on the rank: the local direct
product `P` is elementary, topologically characteristically simple, not of semisimple type and of stacking type, it
contains `G` as a closed subgroup, and it has a chief factor that is isomorphic to `P`. -/
theorem exists_factor (ι : NN Λ D →* H) (hp : TopPerfect H) (hι : IsOpenEmbedding ι) (hn : ι.range.Normal)
    (hR : ∀ R : Subgroup H, R.Normal → IsClosed (R : Set H) → R ≠ ⊥ → ι.range ≤ R) (hE : Elementary H)
    (hΛ : ∀ k l : Λ, ∃ q : Λ ≃o Λ, q k = l) :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ NonAbelian P ∧ ¬ SemisimpleType P ∧ StackingType P ∧
      (∃ s : NN Λ D →* P, IsClosedEmbedding s) ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ Nonempty (Factor K L ≃ₜ* P) := by
  classical
  have := nontrivial_of_base D
  obtain ⟨l⟩ := id ‹Nonempty Λ›
  have hU := isOpen_UU ι hι
  have hUc := isCompact_UU ι hι
  have hP := RP.tdlcsc (I := JJ D l) hU hUc
  have h4 := lemma_4 ι hp hι hn hR l
  have hLn := h4.normal_L
  obtain ⟨q, hq, hqk, -⟩ := exists_labelMap ι hι l
  obtain ⟨e, -⟩ := nonempty_quotientIso q hq hqk
  have hG : Elementary (NN Λ D) := SimpleElementaryGroupsRank.NN.lemma_3 hE
  let j : JJ D l := ⟨.mk' l 0, rfl⟩
  have hs := RP.isClosedEmbedding_single (I := JJ D l) hU hUc j
  have : Nonempty (JJ D l) := ⟨j⟩
  have hK : TDLCSC (KK ι l) := .of_isClosed h4.isClosed_K
  have hKE : Elementary (KK ι l) := hG.of_injective (KK ι l).subtype continuous_subtype_val Subtype.val_injective
  refine ⟨RP (JJ D l) (UU ι), inferInstance, inferInstance, inferInstance,
    (hKE.ranked.of_quotient q hq).elementary, TopCharSimple.of_equiv h4.topCharSimple e, ?_,
    not_semisimpleType hp hU hUc, stackingType ι hp hι hn hR hU hUc hΛ rfl, ⟨_, hs⟩, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_ne_comm hp
    let i : Idx Λ D := .mk' l 0
    exact NonAbelian.of_injective ((RP.single (UU ι) j).comp (NN.sg i)) (hs.injective.comp (NN.sg_injective i))
      ⟨a, b, hab⟩
  · have hLn' := normal_map_single (U := UU ι) hLn j
    obtain ⟨h5, ⟨e'⟩⟩ := h4.map_single hU hUc j
    exact ⟨_, _, hLn', h5, ⟨e'.symm.trans e⟩⟩

omit [NoMinOrder Λ] in
/-- **Lemma 3 (2)** in general form: the rank of the wreath power `G` of `H` is at least the rank of `H`. -/
theorem xi_le_xi_wreath (hE : Elementary H) : xi H ≤ xi (NN Λ D) :=
  xi_le_of_injective (SimpleElementaryGroupsRank.NN.lemma_3 hE).ranked (NN.sg (.mk' (Classical.arbitrary Λ) 0))
    (NN.isClosedEmbedding_sg _).continuous (NN.sg_injective _)

end Factor

/-- The rank is an isomorphism invariant. -/
theorem xi_eq_of_equiv {G H : Type u} [Group G] [TopologicalSpace G] [TDLCSC G] [Group H] [TopologicalSpace H]
    (f : G ≃ₜ* H) (hH : Elementary H) : xi G = xi H :=
  have := hH.tdlcsc
  le_antisymm (xi_le_of_injective hH.ranked f.toMulEquiv.toMonoidHom f.continuous f.injective)
    (xi_le_of_injective (hH.ranked.of_injective f.toMulEquiv.toMonoidHom f.continuous f.injective)
      f.symm.toMulEquiv.toMonoidHom f.symm.continuous f.symm.injective)

/-- A chief factor of rank greater than 3 is robust. -/
theorem robust_of_rank {G : Type u} [Group G] [TopologicalSpace G] [TDLCSC G] {K L : Subgroup G} [L.Normal]
    (h : IsChiefFactor K L) (hr : 3 < xi (Factor K L)) : Robust K L := by
  intro K' L' _ h' _ ha
  have key : ¬ (CompactSpace (Factor K' L') ∨ QuasiDiscrete (Factor K' L')) := fun hF =>
    hr.not_ge (xi_le_of (rankLE_three_of_associated h.normal_K h'.normal_K h'.isClosed_K h'.isClosed_L ha hF))
  exact ⟨fun h => key (.inl h), fun h => key (.inr h)⟩

open scoped Pointwise in
/-- A chief factor of a topological group is associated with itself. -/
theorem IsChiefFactor.associated_self {G : Type u} [Group G] [TopologicalSpace G] {K L : Subgroup G}
    (h : IsChiefFactor K L) : Associated K L K L := by
  have h1 : (L : Set G) * (L : Set G) = L := coe_mul_coe L
  have h2 : (K : Set G) ∩ closure ((L : Set G) * (L : Set G)) = L := by
    rw [h1, h.isClosed_L.closure_eq]
    exact inter_eq_right.2 h.lt.le
  exact ⟨rfl, h2, h2⟩

/-- A robust non-abelian chief factor is not compact and not quasi-discrete. -/
theorem Robust.not_compact_not_quasiDiscrete {G : Type u} [Group G] [TopologicalSpace G] {K L : Subgroup G}
    [L.Normal] (hr : Robust K L) (h : IsChiefFactor K L) (hn : NonAbelian (Factor K L)) :
    ¬ CompactSpace (Factor K L) ∧ ¬ QuasiDiscrete (Factor K L) :=
  hr K L h hn h.associated_self

/-- **Remark 3** without a condition on the rank.  Every admissible group `B` embeds as a closed subgroup in a group
`P` with a chief factor isomorphic to `P`.  The chief factor is robust if the rank of `P` is greater than 3. -/
theorem exists_of_admissible_any_rank {B : Type u} [Group B] [TopologicalSpace B] (hB : Admissible B) :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ xi B ≤ xi P ∧ ¬ SemisimpleType P ∧ StackingType P ∧
      (∃ b : B →* P, IsClosedEmbedding b) ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧
        (3 < xi P → Robust K L) ∧ Nonempty (Factor K L ≃ₜ* P) := by
  have := hB.elementary.tdlcsc
  obtain ⟨Z, _, _, _, _, hZ⟩ := hB.action
  have hnt : Nontrivial Z := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨a, b, hab⟩ := hB.nontrivial
    exact hab (FaithfulSMul.eq_of_smul_eq_smul (α := Z) fun z => Subsingleton.elim _ _)
  obtain ⟨o⟩ := hnt.to_nonempty
  obtain ⟨U, hU, hUc, hUo⟩ := exists_compactOpen ((hZ o).mem_nhds (one_mem _))
  let D₀ : Base B := { Z := Z, o := o, U := U, fix := fun u hu => hUo hu }
  have : D₀.CompactOpen := ⟨hU, hUc⟩
  let _ : TopologicalSpace thompsonQ := ⊥
  have : DiscreteTopology thompsonQ := ⟨rfl⟩
  let τ : thompsonQ →* (Dy01 ≃o Dy01) := dyAct.comp thompsonQ.subtype
  have hτ : Function.Injective τ := dyAct_injective.comp Subtype.val_injective
  obtain ⟨a⟩ := (inferInstance : Nonempty Dy01)
  obtain ⟨_, _, _, hH, -, -, ⟨e, -, he⟩, b, hb⟩ :=
    lemma_2 (D₀ := D₀) (consIso Dy01 a) hτ thompsonQ_transitive hB.elementary hB.perfect
  let D := DA (H0_le_Hω (consIso Dy01 a) τ (D₀ := D₀))
  let ι : NN Dy01 D →* Hω (consIso Dy01 a) τ D₀ := e.toMulEquiv.toMonoidHom.comp SemidirectProduct.inl
  have hι : IsOpenEmbedding ι := e.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_inl
  have hr1 : ι.range = (SemidirectProduct.inl : NN Dy01 D →* HH D τ).range.map e.toMulEquiv.toMonoidHom :=
    (MonoidHom.map_range _ _).symm
  have hn : ι.range.Normal := by
    rw [hr1, SemidirectProduct.range_inl_eq_ker_rightHom]
    exact (MonoidHom.normal_ker _).map _ e.surjective
  obtain ⟨P, _, _, hPt, hP, h1, h2, h3, h4, ⟨s, hs⟩, K, L, hL, h5, ⟨f⟩⟩ := exists_factor ι hH.perfect hι hn
    (fun R hRn hRc hR1 => by rintro _ ⟨g, rfl⟩; exact he R hRn hRc hR1 g) hH.elementary
    fun k l => (thompsonQ_transitive k l).imp' τ fun _ h => h
  have := hP.tdlcsc
  let i : Idx Dy01 D := .mk' a 0
  have hBP : IsClosedEmbedding ((s.comp (NN.sg i)).comp b) := (hs.comp (NN.isClosedEmbedding_sg i)).comp hb
  have hf : xi (Factor K L) = xi P := by
    have : TDLCSC K := .of_isClosed h5.isClosed_K
    have : TDLCSC (Factor K L) := .quotient _ (h5.isClosed_L.preimage continuous_subtype_val)
    exact xi_eq_of_equiv f hP
  exact ⟨P, _, _, hPt, hP, h1, xi_le_of_injective hP.ranked _ hBP.continuous hBP.injective, h3, h4, ⟨_, hBP⟩, K, L,
    hL, h5, h2.of_injective f.symm.toMulEquiv.toMonoidHom f.symm.injective,
    fun h => robust_of_rank h5 (hf ▸ h), ⟨f⟩⟩

/-- **Remark 3**, first part, with the Theorem and Remark 1.  Every admissible group `B` of rank greater than `ω + 1`
embeds as a closed subgroup in a group `P` as in the Theorem. -/
theorem exists_of_admissible {B : Type u} [Group B] [TopologicalSpace B] (hB : Admissible B)
    (hr : ω + 1 < xi B) :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ ω + 1 < xi P ∧ ¬ SemisimpleType P ∧ StackingType P ∧
      (∃ b : B →* P, IsClosedEmbedding b) ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧ Robust K L ∧
        Nonempty (Factor K L ≃ₜ* P) := by
  have := hB.elementary.tdlcsc
  obtain ⟨P, _, _, hPt, hP, h1, h2, h3, h4, hb, K, L, hL, h5, h6, h7, h8⟩ := exists_of_admissible_any_rank hB
  have hrP : ω + 1 < xi P := hr.trans_le h2
  exact ⟨P, _, _, hPt, hP, h1, hrP, h3, h4, hb, K, L, hL, h5, h6,
    h7 (((Ordinal.natCast_lt_omega0 3).trans_le le_self_add).trans hrP), h8⟩

/-- **Remark 3.** For every countable ordinal `α` there is a group `P` as in the Theorem of rank at least `α`. -/
theorem exists_self_chief_factor_rank (α : Ordinal.{0}) (hα : α < ω₁) :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ ω + 1 < xi P ∧ α ≤ xi P ∧ ¬ SemisimpleType P ∧ StackingType P ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧ Robust K L ∧
        Nonempty (Factor K L ≃ₜ* P) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hω : (ω + 2 : Ordinal.{0}) < ω₁ := Ordinal.isPrincipal_add_omega 1 Ordinal.omega0_lt_omega_one
    ((Ordinal.natCast_lt_omega0 2).trans Ordinal.omega0_lt_omega_one)
  obtain ⟨G, _, _, -, hG, -, -, -, h⟩ := proposition_8 2 (max α (ω + 2)) (max_lt hα hω)
  obtain ⟨B, _, _, C, r, hB, hC, hr⟩ := lemma_1 hG.elementary
  have := hG.elementary.tdlcsc
  have := hB.elementary.tdlcsc
  have := TDLCSC.of_isClosed hC
  have hC' : Ranked C := hB.elementary.ranked.of_injective C.subtype continuous_subtype_val Subtype.val_injective
  have h1 : max α (ω + 2) ≤ xi B := h.trans ((xi_le_of_quotient hC' r hr).trans
    (xi_le_of_injective hB.elementary.ranked C.subtype continuous_subtype_val Subtype.val_injective))
  have h2 : (ω + 1 : Ordinal.{0}) < ω + 2 := by
    rw [← one_add_one_eq_two, ← add_assoc]; exact lt_add_one _
  obtain ⟨P, _, _, _, hP, h3, h4, h5, h6, ⟨b, hb⟩, h7⟩ :=
    exists_of_admissible hB (h2.trans_le ((le_max_right _ _).trans h1))
  have := hP.tdlcsc
  exact ⟨P, _, _, inferInstance, hP, h3, h4, ((le_max_left _ _).trans h1).trans
    (xi_le_of_injective hP.ranked b hb.continuous hb.injective), h5, h6, h7⟩

/-- **Remark 3** as stated: such groups `P` exist with rank at least `ω ^ n + 2` for every `n`. -/
theorem exists_self_chief_factor_omega_pow (n : ℕ) :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ ω + 1 < xi P ∧ ω ^ n + 2 ≤ xi P ∧ ¬ SemisimpleType P ∧ StackingType P ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧ Robust K L ∧
        Nonempty (Factor K L ≃ₜ* P) := by
  refine exists_self_chief_factor_rank _ ?_
  have h2 : ∀ n : ℕ, (n : Ordinal.{0}) < ω₁ := fun n =>
    (Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one
  rw [← Ordinal.opow_natCast]
  exact Ordinal.isPrincipal_add_omega 1 (Ordinal.isPrincipal_opow_omega 1 Ordinal.omega0_lt_omega_one (h2 n)) (h2 2)

/-- **Theorem.** There is a topologically characteristically simple elementary group `P` with `ξ(P) > ω + 1` that is
not of semisimple type and has a robust non-abelian chief factor isomorphic to `P`. -/
theorem exists_self_chief_factor :
    ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P), Elementary P ∧
      TopCharSimple P ∧ ω + 1 < xi P ∧ ¬ SemisimpleType P ∧
      ∃ (K L : Subgroup P) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧ Robust K L ∧
        Nonempty (Factor K L ≃ₜ* P) := by
  obtain ⟨P, _, _, _, h1, h2, h3, -, h4, -, h5⟩ := exists_self_chief_factor_rank 0 (Ordinal.omega_pos 1)
  exact ⟨P, _, _, inferInstance, h1, h2, h3, h4, h5⟩

/-- **Remark 2.** The rank of an elementary group is a countable ordinal, and there is no infinite sequence of
nontrivial elementary groups in which every group is isomorphic to the discrete residual of a compactly generated
open subgroup of the preceding one. -/
theorem remark_2 :
    (∀ (G : Type u) [Group G] [TopologicalSpace G], Elementary G → xi G < ω₁) ∧
      ¬ ∃ (G : ℕ → Type u) (_ : ∀ n, Group (G n)) (_ : ∀ n, TopologicalSpace (G n)),
        ∀ n, Elementary (G n) ∧ Nontrivial (G n) ∧ ∃ O : Subgroup (G n), IsOpen (O : Set (G n)) ∧ CG O ∧
          Nonempty (G (n + 1) ≃ₜ* Res O) := by
  refine ⟨fun G _ _ h => have := h.tdlcsc; xi_lt_omega_one h.ranked, ?_⟩
  rintro ⟨G, _, _, h⟩
  refine (wellFounded_lt (α := Ordinal.{u})).not_rel_apply_succ (fun n => xi (G n)) |>.elim fun n hn => hn ?_
  obtain ⟨hE, hnt, O, hO, hOc, ⟨f⟩⟩ := h n
  have := hE.tdlcsc
  have := (h (n + 1)).1.tdlcsc
  have : TDLCSC O := .of_isOpen hO
  have : TDLCSC (Res O) := .of_isClosed res_closed
  exact (xi_eq_of_equiv f hE.ranked.res.elementary).trans_lt (xi_res_lt hE.ranked hO hOc)

/-! ### Question 8.25 -/

/-- The groups at which the process of Question 8.25 stops: abelian groups, elementary groups of rank at most `ω + 1`
and groups of semisimple type. -/
def Stops (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  (∀ a b : G, a * b = b * a) ∨ (Elementary G ∧ xi G ≤ ω + 1) ∨ SemisimpleType G

/-- A sequence `G₀, G₁, …` as in Question 8.25 that does not end: the group `G₀` is a topologically characteristically
simple locally compact second countable group, no `Gₙ` is one of the groups at which the process stops, and `Gₙ₊₁` is
(isomorphic to) a robust non-abelian chief factor of `Gₙ`. -/
structure InfiniteProcess where
  G : ℕ → Type u
  [group : ∀ n, Group (G n)]
  [top : ∀ n, TopologicalSpace (G n)]
  [topGroup : ∀ n, IsTopologicalGroup (G n)]
  [t2 : ∀ n, T2Space (G n)]
  [locallyCompact : ∀ n, LocallyCompactSpace (G n)]
  [secondCountable : ∀ n, SecondCountableTopology (G n)]
  charSimple : TopCharSimple (G 0)
  not_stops : ∀ n, ¬ Stops (G n)
  step : ∀ n, ∃ (K L : Subgroup (G n)) (_ : L.Normal), IsChiefFactor K L ∧ NonAbelian (Factor K L) ∧
    Robust K L ∧ Nonempty (Factor K L ≃ₜ* G (n + 1))

attribute [instance] InfiniteProcess.group InfiniteProcess.top

/-- **The answer to both parts of Question 8.25 is no.** There is a sequence as in the question that does not end and
starts with an elementary group.  All its groups are elementary. -/
theorem question_8_25 : ∃ S : InfiniteProcess.{0}, ∀ n, Elementary (S.G n) := by
  obtain ⟨P, _, _, _, h1, h2, h3, h4, K, L, hL, h5, h6, h7, h8⟩ := exists_self_chief_factor
  have := h1.tdlcsc
  refine ⟨{ G := fun _ => P, charSimple := h2, not_stops := fun _ => ?_, step := fun _ => ⟨K, L, hL, h5, h6, h7, h8⟩ },
    fun _ => h1⟩
  rintro (h | ⟨-, h⟩ | h)
  · obtain ⟨a, b, hab⟩ := h6
    obtain ⟨f⟩ := h8
    exact hab (f.injective (by rw [map_mul, map_mul, h]))
  · exact h3.not_ge h
  · exact h4 h

end ElementarySelfChiefFactor
