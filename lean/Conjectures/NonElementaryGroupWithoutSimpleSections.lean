import Conjectures.NonElementaryGroupWithoutSimpleSections.NonElementary
import Conjectures.NonElementaryGroupWithoutSimpleSections.Descent
import Conjectures.NonElementaryGroupWithoutSimpleSections.Sequences

/-!
# A non-elementary group without simple sections

This module formalizes the written proof in `results/non-elementary-group-without-simple-sections/PROOF.md`.
The class of elementary groups (`Elementary`), the class `𝒮` (`ClassS`) and the statement `Problem92` are the ones
of `Conjectures.AmenableNonElementaryGroup`.

* `theorem_1`: there is a compactly generated t.d.l.c.s.c. group that is not elementary and has no closed
  subgroups `N ⊴ H` with `H/N ∈ 𝒮`.
* `problem_9_2_negative`: the answer to Problem 9.2 of Caprace and Monod is negative.
* `kourovka_19_70_negative`: the answer to Problem 19.70 of the Kourovka Notebook is negative.
* `remark_1`: every t.d.l.c.s.c. group with a continuous injective homomorphism to the group `GG` of Theorem 1
  has no section in `𝒮`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Topology AmenableNonElementaryGroup

/-- A t.d.l.c.s.c. group with a continuous injective homomorphism to `G` has no continuous homomorphism onto a
group in `𝒮`. -/
theorem no_quotient_of_injective {H : Type} [Group H] [TopologicalSpace H] [TDLCSC H] (ρ : H →* GG)
    (hρ : Continuous ρ) (hinj : Function.Injective ρ) {S : Type} [Group S] [TopologicalSpace S] (hS : ClassS S)
    (χ : H →* S) (hχ : Continuous χ) (hsurj : Function.Surjective χ) : False := by
  have := hS.tdlc
  have hq : IsOpenQuotientMap χ := ⟨hsurj, hχ, χ.isOpenMap_of_sigmaCompact hsurj hχ⟩
  have : TDLCSC S := .of_quotient χ hq
  -- a compactly generated open subgroup `J` of `H` with `χ(J) = S`
  let T : S →* (⊤ : Subgroup S) := Subgroup.topEquiv.symm.toMonoidHom
  have hT : CG (⊤ : Subgroup S) :=
    hS.cg.of_surjective T (continuous_id.subtype_mk _) Subgroup.topEquiv.symm.surjective
  obtain ⟨J, hJ, hJc, hJχ⟩ := exists_cg_map_eq hq isOpen_univ hT
  have : TDLCSC J := .of_isOpen hJ
  refine no_quotient (φ := χ.comp J.subtype) (ρ := ρ.comp J.subtype) hS ⟨?_, hχ.comp continuous_subtype_val,
    hq.isOpenMap.comp hJ.isOpenMap_subtype_val⟩ hJc (hρ.comp continuous_subtype_val) fun x hx => ?_
  · rw [← MonoidHom.range_eq_top, ← map_eq_range]; exact hJχ
  · have : (x : H) = 1 := hinj (hx.trans (map_one ρ).symm)
    change χ x = 1
    rw [this, map_one]

/-- **Remark 1**: a t.d.l.c.s.c. group with a continuous injective homomorphism to the group `GG` has no section
in `𝒮`. -/
theorem remark_1 {G : Type} [Group G] [TopologicalSpace G] [TDLCSC G] (ρ : G →* GG) (hρ : Continuous ρ)
    (hinj : Function.Injective ρ) : ¬ ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      IsClosed (H : Set G) ∧ IsClosed (N : Set H) ∧ ClassS (H ⧸ N) := by
  rintro ⟨H, N, _, hH, -, hS⟩
  have : TDLCSC H := .of_isClosed hH
  have hq := isOpenQuotientMap_mk N
  exact no_quotient_of_injective (ρ.comp H.subtype) (hρ.comp continuous_subtype_val)
    (hinj.comp Subtype.val_injective) hS (QuotientGroup.mk' N) hq.continuous hq.surjective

/-- **Theorem 1.** There is a compactly generated t.d.l.c.s.c. group that is not elementary and has no closed
subgroups `N ⊴ H` with `H/N ∈ 𝒮`. -/
theorem theorem_1 : ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TDLCSC G), CG G ∧ ¬ Elementary G ∧
    ¬ ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      IsClosed (H : Set G) ∧ IsClosed (N : Set H) ∧ ClassS (H ⧸ N) :=
  ⟨GG, _, _, inferInstance, cg_GG, not_elementary_GG,
    remark_1 (MonoidHom.id GG) continuous_id Function.injective_id⟩

/-- The answer to Problem 9.2 of Caprace and Monod is negative.  This is also the negative answer to Question 1.1
of Reid. -/
theorem problem_9_2_negative : ¬ Problem92 := fun h => by
  obtain ⟨G, _, _, _, -, hE, hS⟩ := theorem_1
  exact hS (h G hE)

/-- The answer to Problem 19.70 of the Kourovka Notebook is negative: it is not true that every non-elementary
t.d.l.c.s.c. group has a compactly generated closed subgroup with a continuous homomorphism onto a group
in `𝒮`. -/
theorem kourovka_19_70_negative :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [TDLCSC G], ¬ Elementary G →
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ CG H ∧
        ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (χ : H →* S),
          ClassS S ∧ Continuous χ ∧ Function.Surjective χ := by
  intro h
  obtain ⟨H, hH, -, S, _, _, χ, hS, hχ, hs⟩ := h GG not_elementary_GG
  have : TDLCSC H := .of_isClosed hH
  exact no_quotient_of_injective H.subtype continuous_subtype_val Subtype.val_injective hS χ hχ hs

/-! ### The generators on `I × 𝒱(X)` -/

namespace Seq

variable {Y : Type*} {o : Y}

/-- The sequence `t(v)`: the entries `v_l` move to the places `l + 1`. -/
def shift (v : Seq o) : Seq o where
  height := v.height + 1
  entry l := v.entry (l - 1)
  entry_le l hl := v.entry_le _ (by omega)
  finite := (v.finite.image (· + 1)).subset fun l hl => ⟨l - 1, hl, sub_add_cancel l 1⟩

end Seq

theorem comp_tr (π : Equiv.Perm Ix) (k : ℤ) (x : X) : (tr π k x).comp = π x.comp := by
  have h := (comp_eq_of (tr_mem π k) (x := x) (y := X.sp x.comp 0) rfl).1
  rwa [tr_sp] at h

theorem ht_tr (π : Equiv.Perm Ix) (k : ℤ) (x : X) : (tr π k x).ht = x.ht + k := by
  have h := (comp_eq_of (tr_mem π k) (x := x) (y := X.sp x.comp 0) rfl).2
  rw [tr_sp, X.ht_sp, X.ht_sp] at h
  omega

theorem last_tr (π : Equiv.Perm Ix) (k : ℤ) (x : X) : (tr π k x).last = x.last := by
  conv_lhs => rw [← X.ch_par_last x, tr_ch, X.last_ch]

theorem ent_tr (π : Equiv.Perm Ix) (k : ℤ) (x : X) (l : ℤ) : ent (tr π k x) l = ent x (l - k) := by
  rw [ent, ent, ht_tr, ← map_iter (tr_mem π k), last_tr, show l - (x.ht + k) - 1 = l - k - x.ht - 1 by ring]
  exact if_congr (by omega) rfl rfl

/-- `b(l, q; v) = (l + 1, q; v)`. -/
theorem seqEquiv_pb (x : X) :
    seqEquiv (pb x) = (((seqEquiv x).1.1 + 1, (seqEquiv x).1.2), (seqEquiv x).2) :=
  Prod.ext (comp_tr _ _ x) (Seq.ext ((ht_tr _ _ x).trans (add_zero _))
    (funext fun l => (ent_tr _ _ x l).trans (by rw [sub_zero]; rfl)))

/-- `c(0, q; v) = (0, q + 1; v)`, and `c(l, q; v) = (l, q; v)` for `l ≠ 0`. -/
theorem seqEquiv_pc (x : X) :
    seqEquiv (pc x) = (if (seqEquiv x).1.1 = 0 then ((seqEquiv x).1.1, (seqEquiv x).1.2 + 1) else (seqEquiv x).1,
      (seqEquiv x).2) :=
  Prod.ext (comp_tr _ _ x) (Seq.ext ((ht_tr _ _ x).trans (add_zero _))
    (funext fun l => (ent_tr _ _ x l).trans (by rw [sub_zero]; rfl)))

/-- `t(i; v) = (i; t(v))`. -/
theorem seqEquiv_pt (x : X) : seqEquiv (pt x) = ((seqEquiv x).1, (seqEquiv x).2.shift) :=
  Prod.ext (comp_tr _ _ x) (Seq.ext (ht_tr _ _ x) (funext (ent_tr _ _ x)))

/-! ### Other universes -/

section Universe

universe u v

/-- A topological group whose underlying set is small has a copy in `Type`. -/
theorem exists_copy (K : Type u) [Group K] [TopologicalSpace K] [Small.{0} K] :
    ∃ (K₀ : Type) (_ : Group K₀) (_ : TopologicalSpace K₀) (e : K₀ ≃* K), IsHomeomorph e := by
  let τ : TopologicalSpace (Shrink.{0} K) := .induced (Shrink.mulEquiv (α := K)) inferInstance
  exact ⟨Shrink.{0} K, inferInstance, τ, Shrink.mulEquiv,
    isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨⟨rfl⟩, Shrink.mulEquiv.injective⟩, Shrink.mulEquiv.surjective⟩⟩

/-- `no_quotient_of_injective` for groups in arbitrary universes. -/
theorem no_quotient_of_injective_universe {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] (ρ : H →* GG)
    (hρ : Continuous ρ) (hinj : Function.Injective ρ) {S : Type v} [Group S] [TopologicalSpace S] (hS : ClassS S)
    (χ : H →* S) (hχ : Continuous χ) (hsurj : Function.Surjective χ) : False := by
  have := hS.tdlc
  have : Small.{0} H := small_of_injective hinj
  have : Small.{0} S := small_of_surjective hsurj
  have : TDLCSC S := .of_quotient χ ⟨hsurj, hχ, χ.isOpenMap_of_sigmaCompact hsurj hχ⟩
  obtain ⟨H₀, _, _, e, he⟩ := exists_copy H
  obtain ⟨S₀, _, _, d, hd⟩ := exists_copy S
  have hdi : Continuous d.symm := hd.isInducing.continuous_iff.2 (by simpa [Function.comp_def] using continuous_id')
  have : IsTopologicalGroup H₀ := he.isInducing.isTopologicalGroup e
  have : IsTopologicalGroup S₀ := hd.isInducing.isTopologicalGroup d
  have : TDLCSC H₀ := .of_isClosedEmbedding e.toMonoidHom he.isClosedEmbedding
  have : TDLCSC S₀ := .of_isClosedEmbedding d.toMonoidHom hd.isClosedEmbedding
  have hS₀ : ClassS S₀ :=
    { tdlc := inferInstance
      not_discrete := fun h => hS.not_discrete ((hd.homeomorph d).symm.isEmbedding.discreteTopology)
      cg := hS.cg.of_surjective d.symm.toMonoidHom hdi d.symm.surjective
      simple := by
        refine ⟨have := hS.simple.1; d.symm.injective.nontrivial, fun N hN hNc => ?_⟩
        have h1 : N = (N.comap d.symm.toMonoidHom).comap d.toMonoidHom := by
          ext x; simp
        rcases hS.simple.2 (N.comap d.symm.toMonoidHom) (hN.comap _) (hNc.preimage hdi) with h | h
        · left
          rw [h1, h]
          ext x
          simp
        · right
          rw [h1, h, Subgroup.comap_top] }
  exact no_quotient_of_injective (ρ.comp e.toMonoidHom) (hρ.comp he.continuous) (hinj.comp e.injective) hS₀
    ((d.symm.toMonoidHom.comp χ).comp e.toMonoidHom) (hdi.comp (hχ.comp he.continuous))
    (d.symm.surjective.comp (hsurj.comp e.surjective))

/-- **Remark 1** in every universe. -/
theorem remark_1_universe {G : Type u} [Group G] [TopologicalSpace G] [TDLCSC G] (ρ : G →* GG)
    (hρ : Continuous ρ) (hinj : Function.Injective ρ) : ¬ ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      IsClosed (H : Set G) ∧ IsClosed (N : Set H) ∧ ClassS (H ⧸ N) := by
  rintro ⟨H, N, _, hH, -, hS⟩
  have : TDLCSC H := .of_isClosed hH
  have hq := isOpenQuotientMap_mk N
  exact no_quotient_of_injective_universe (ρ.comp H.subtype) (hρ.comp continuous_subtype_val)
    (hinj.comp Subtype.val_injective) hS (QuotientGroup.mk' N) hq.continuous hq.surjective

/-- **Theorem 1** in every universe. -/
theorem theorem_1_universe : ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : TDLCSC G),
    CG G ∧ ¬ Elementary G ∧ ¬ ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      IsClosed (H : Set G) ∧ IsClosed (N : Set H) ∧ ClassS (H ⧸ N) := by
  let d : ULift.{u} GG →* GG := MulEquiv.ulift.toMonoidHom
  let e : GG →* ULift.{u} GG := MulEquiv.ulift.symm.toMonoidHom
  have hd : IsClosedEmbedding d := Homeomorph.ulift.isClosedEmbedding
  have he : Continuous e := Homeomorph.ulift.symm.continuous
  have : IsTopologicalGroup (ULift.{u} GG) := hd.isInducing.isTopologicalGroup d
  have : TDLCSC (ULift.{u} GG) := .of_isClosedEmbedding d hd
  exact ⟨ULift.{u} GG, _, _, inferInstance, cg_GG.of_surjective e he fun x => ⟨x.down, rfl⟩,
    fun h => not_elementary_GG (h.of_injective' e he fun x y h => congrArg ULift.down h),
    remark_1_universe d hd.continuous hd.injective⟩

end Universe

end NonElementaryGroupWithoutSimpleSections
