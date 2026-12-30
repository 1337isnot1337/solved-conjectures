import Conjectures.SimpleElementaryGroupsRank.Extension
import Conjectures.SimpleElementaryGroupsRank.Limit
import Conjectures.SimpleElementaryGroupsRank.ThompsonPerfect

/-!
# Theorem 1: every elementary group is a quotient of a closed subgroup of a simple one

Proposition 5 gives the step from an admissible group `H` to an admissible group `H'`.  We iterate it,
starting with the group of Lemma 1, and apply the limit construction to the resulting tower.
-/

namespace SimpleElementaryGroupsRank

open Set Topology Filter
open AmenableNonElementaryGroup hiding map_mul

universe u

/-- **Proposition 5** for the commutator subgroup `Q` of Thompson's group, with the choice of the point `o`
and of the compact open subgroup `U` of its stabiliser.  The group `P` is `H' = N ⋊ Q`. -/
theorem exists_step {H : Type u} [Group H] [TopologicalSpace H] (hH : Admissible H) :
    ∃ (P : Type u) (_ : Group P) (_ : TopologicalSpace P) (N L : Subgroup P) (p : L →* H),
      Admissible P ∧ IsOpen (L : Set P) ∧ L ≤ N ∧ IsOpenQuotientMap p ∧ IsCompact (p.ker : Set L) ∧
        ∀ R : Subgroup P, R.Normal → IsClosed (R : Set P) → R ≠ ⊥ → N ≤ R := by
  have := hH.elementary.tdlcsc
  obtain ⟨Z, _, -, _, _, hZ⟩ := hH.action
  have hnt : Nontrivial Z := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨a, b, hab⟩ := hH.nontrivial
    exact hab (FaithfulSMul.eq_of_smul_eq_smul (α := Z) fun z => Subsingleton.elim _ _)
  obtain ⟨o⟩ := hnt.to_nonempty
  obtain ⟨U, hU, hUc, hUo⟩ := exists_compactOpen ((hZ o).mem_nhds (one_mem _))
  let D : Base H := { Z := Z, o := o, U := U, fix := fun u hu => hUo hu }
  have : D.CompactOpen := ⟨hU, hUc⟩
  let _ : TopologicalSpace thompsonQ := ⊥
  have : DiscreteTopology thompsonQ := ⟨rfl⟩
  let τ : thompsonQ →* (Dy01 ≃o Dy01) := dyAct.comp thompsonQ.subtype
  have hτ : Function.Injective τ := dyAct_injective.comp Subtype.val_injective
  obtain ⟨L, p, h1, h2, h3, h4⟩ := proposition_5_3 (D := D) (τ := τ)
  exact ⟨HH D τ, _, _, _, L, p, proposition_5_1 hτ hH.elementary hH.perfect, h1, h2, h3, h4,
    fun R hn hR hR1 => proposition_5_2 hτ thompsonQ_transitive hH.perfect hn hR hR1⟩

/-- An admissible group with its structure. -/
structure Adm where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  adm : Admissible H

attribute [instance] Adm.group Adm.top

/-- The data of Proposition 5. -/
structure Step (A : Adm.{u}) where
  next : Adm.{u}
  N : Subgroup next.H
  L : Subgroup next.H
  p : L →* A.H
  isOpen_L : IsOpen (L : Set next.H)
  L_le : L ≤ N
  hp : IsOpenQuotientMap p
  isCompact_ker : IsCompact (p.ker : Set L)
  N_le : ∀ R : Subgroup next.H, R.Normal → IsClosed (R : Set next.H) → R ≠ ⊥ → N ≤ R

theorem nonempty_step (A : Adm.{u}) : Nonempty (Step A) := by
  obtain ⟨P, _, _, N, L, p, h, h1, h2, h3, h4, h5⟩ := exists_step A.adm
  exact ⟨⟨⟨P, h⟩, N, L, p, h1, h2, h3, h4, h5⟩⟩

/-- The iteration of Proposition 5. -/
noncomputable def admSeq (A : Adm.{u}) : ℕ → Adm.{u}
  | 0 => A
  | n + 1 => (nonempty_step (admSeq A n)).some.next

/-- The tower of the groups `H 0 = A`, `H (n + 1) = (H n)'`. -/
noncomputable def tower (A : Adm.{u}) : Tower.{u} where
  H n := (admSeq A n).H
  elementary n := (admSeq A n).adm.elementary
  nontrivial := A.adm.nontrivial
  L n := (nonempty_step (admSeq A n)).some.L
  isOpen_L n := (nonempty_step (admSeq A n)).some.isOpen_L
  p n := (nonempty_step (admSeq A n)).some.p
  hp n := (nonempty_step (admSeq A n)).some.hp
  isCompact_ker n := (nonempty_step (admSeq A n)).some.isCompact_ker
  N n := (nonempty_step (admSeq A n)).some.N
  L_le n := (nonempty_step (admSeq A n)).some.L_le
  N_le n := (nonempty_step (admSeq A n)).some.N_le

/-- **Theorem 1.** For every elementary group `G` there are a topologically simple elementary group `S`, a
closed subgroup `C` of `S` and a continuous open surjection `C → G`.  In particular `ξ(G) ≤ ξ(S)`. -/
theorem theorem_1 {G : Type u} [Group G] [TopologicalSpace G] (hG : Elementary G) :
    ∃ (S : Type u) (_ : Group S) (_ : TopologicalSpace S) (C : Subgroup S) (q : C →* G),
      Elementary S ∧ TopologicallySimple S ∧ IsClosed (C : Set S) ∧ IsOpenQuotientMap q ∧
        xi G ≤ xi S := by
  obtain ⟨H, _, _, K, r, hH, hK, hr⟩ := lemma_1 hG
  obtain ⟨S, _, _, P, q, hS, hSs, hP, hq⟩ := (tower ⟨H, hH⟩).exists_simple
  have := hG.tdlcsc
  have := hS.tdlcsc
  let q : P →* H := q
  have hq : IsOpenQuotientMap q := hq
  let C : Subgroup S := (K.comap q).map P.subtype
  have hC : IsClosed (C : Set S) := (P.isClosed_of_isOpen hP).isClosedEmbedding_subtypeVal.isClosedMap _
    (hK.preimage hq.continuous)
  have := TDLCSC.of_isClosed hC
  have hCP : C ≤ P := Subgroup.map_subtype_le _
  let f : C →* K := (q.comp (Subgroup.inclusion hCP)).codRestrict K (by
    rintro ⟨_, x, hx, rfl⟩
    exact hx)
  have hf : Continuous f := (hq.continuous.comp (continuous_inclusion hCP)).subtype_mk _
  have hfs : Function.Surjective f := fun k => by
    obtain ⟨x, hx⟩ := hq.surjective k.1
    have hxK : x ∈ K.comap q := by
      change q x ∈ K
      rw [hx]; exact k.2
    exact ⟨⟨x.1, x, hxK, rfl⟩, Subtype.ext hx⟩
  have h1 : Continuous (r.comp f) := hr.continuous.comp hf
  have h2 : Function.Surjective (r.comp f) := hr.surjective.comp hfs
  have h3 : IsOpenQuotientMap (r.comp f) := ⟨h2, h1, MonoidHom.isOpenMap_of_sigmaCompact _ h2 h1⟩
  have h4 : Ranked C := hS.ranked.of_injective C.subtype continuous_subtype_val Subtype.val_injective
  exact ⟨S, _, _, C, r.comp f, hS, hSs, hC, h3, (xi_le_of_quotient h4 _ h3).trans
    (xi_le_of_injective hS.ranked C.subtype continuous_subtype_val Subtype.val_injective)⟩

end SimpleElementaryGroupsRank
