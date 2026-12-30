import Conjectures.AmenableNonElementaryGroup.Amenable
import Conjectures.AmenableNonElementaryGroup.NatReiter
import Conjectures.AmenableNonElementaryGroup.PermTopology
import Conjectures.AmenableNonElementaryGroup.ProP
import Mathlib.Data.Finsupp.Encodable

/-!
# Lemma 9 and Lemma 10

`MSet p` is the set `𝓜` of all closed subgroups of `Sym(ℕ)` that are amenable and have a pro-`p` compact
open subgroup.  `lemma_9` says that it is a Borel set.  `Prec` is the relation `≺`, and `lemma_10` says
that it is an analytic subset of `𝓜 × 𝓜`.
-/

namespace AmenableNonElementaryGroup

open Topology Filter MeasureTheory

/-- The pointwise stabiliser `M_(a)`. -/
def St (M : Subgroup PermN) (a : List ℕ) : Subgroup PermN where
  carrier := {g | g ∈ M ∧ a.map g = a}
  one_mem' := ⟨M.one_mem, by simp⟩
  mul_mem' {g h} hg hh := ⟨M.mul_mem hg.1 hh.1, by
    rw [Equiv.Perm.coe_mul, ← List.map_map, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨M.inv_mem hg.1, by
    conv_lhs => rw [← hg.2]
    rw [List.map_map, ← Equiv.Perm.coe_mul, inv_mul_cancel]; simp⟩

theorem mem_St {M : Subgroup PermN} {a : List ℕ} {g : PermN} : g ∈ St M a ↔ g ∈ M ∧ a.map g = a :=
  Iff.rfl

theorem map_mul (g h : PermN) (a : List ℕ) : a.map (g * h : PermN) = (a.map h).map g := by
  rw [Equiv.Perm.coe_mul, List.map_map]

theorem inv_mul_mem_St {M : Subgroup PermN} {a : List ℕ} {g h : PermN} (hg : g ∈ M) (hh : h ∈ M)
    (H : a.map g = a.map h) : g⁻¹ * h ∈ St M a :=
  ⟨M.mul_mem (M.inv_mem hg) hh, by rw [map_mul, ← H, ← map_mul, inv_mul_cancel]; simp⟩

theorem isOpen_map_eq (a c : List ℕ) : IsOpen {g : PermN | a.map g = c} := by
  rw [isOpen_iff_mem_nhds]
  exact fun g hg => PermN.mem_nhds_iff.2 ⟨a, fun h hh => hh.trans hg⟩

/-- Membership of the image of a list in a set is a clopen condition. -/
theorem isClosed_map_mem (a : List ℕ) (T : Set (List ℕ)) : IsClosed {g : PermN | a.map g ∈ T} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  exact fun g hg => PermN.mem_nhds_iff.2 ⟨a, fun h hh => by
    change ¬ a.map h ∈ T; rw [hh]; exact hg⟩

theorem isClosed_St {M : Subgroup PermN} (hM : IsClosed (M : Set PermN)) (a : List ℕ) :
    IsClosed (St M a : Set PermN) :=
  hM.inter (isClosed_map_mem a {a})

/-- The stabilisers are a neighbourhood base of 1. -/
theorem exists_St_le {M : Subgroup PermN} {W : Set M} (hW : W ∈ 𝓝 (1 : M)) :
    ∃ a, ∀ g : M, (g : PermN) ∈ St M a → g ∈ W := by
  obtain ⟨V, hV, hVW⟩ := (mem_nhds_subtype _ _ _).1 hW
  obtain ⟨a, ha⟩ := PermN.mem_nhds_iff.1 hV
  exact ⟨a, fun g hg => hVW (ha g (by simpa using hg.2))⟩

/-- All orbits of `M_(a)` are finite. -/
def Bounded (M : Subgroup PermN) (a : List ℕ) : Prop :=
  ∀ x, ∃ B, ∀ g ∈ M, a.map g = a → g x ≤ B

/-- `M_(a)` is compact if and only if all its orbits are finite. -/
theorem isCompact_St_iff {M : Subgroup PermN} (hM : IsClosed (M : Set PermN)) {a : List ℕ} :
    IsCompact (St M a : Set PermN) ↔ Bounded M a := by
  constructor
  · intro h x
    obtain ⟨B, hB⟩ := (h.image (PermN.continuous_apply x)).bddAbove
    exact ⟨B, fun g hg hga => hB ⟨g, ⟨hg, hga⟩, rfl⟩⟩
  · intro h
    refine PermN.isCompact_of_bounded (isClosed_St hM a) fun x => ?_
    obtain ⟨B, hB⟩ := h x
    refine ⟨B, fun g hg => ⟨hB g hg.1 hg.2, ?_⟩⟩
    have := (St M a).inv_mem hg
    exact hB g⁻¹ this.1 this.2

/-- `M_(a)` is a compact pro-`p` group. -/
theorem proP_St_iff {p : ℕ} {M : Subgroup PermN} (hM : IsClosed (M : Set PermN)) {a : List ℕ} :
    ProP p (St M a) ↔ Bounded M a ∧ ∀ x, ∃ n : ℕ, ∀ g ∈ M, a.map g = a → (g ^ p ^ n) x = x := by
  rw [← isCompact_St_iff hM]
  have hT : ∀ h : IsCompact (St M a : Set PermN), TDLC (St M a) := fun h =>
    have := isCompact_iff_compactSpace.1 h
    { }
  constructor
  · intro h
    have hc : IsCompact (St M a : Set PermN) := isCompact_iff_compactSpace.2 h.compact
    have := hT hc
    have := h.compact
    refine ⟨hc, fun x => ?_⟩
    have hmono : ∀ (g : PermN) (m n : ℕ), m ≤ n → (g ^ p ^ m) x = x → (g ^ p ^ n) x = x := by
      intro g m n hmn hg
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [pow_add, pow_mul]
      exact Function.IsFixedPt.perm_pow hg _
    have h1 : ∀ n : ℕ, IsOpen {g : St M a | ((g : PermN) ^ p ^ n) x = x} := fun n => by
      have : Continuous fun g : St M a => ((g : PermN) ^ p ^ n) x :=
        (PermN.continuous_apply x).comp (continuous_subtype_val.pow _)
      exact (isOpen_discrete {x}).preimage this
    have h2 : Set.univ ⊆ ⋃ n : ℕ, {g : St M a | ((g : PermN) ^ p ^ n) x = x} := fun g _ => by
      have hW : {k : St M a | (k : PermN) x = x} ∈ 𝓝 1 :=
        (((PermN.continuous_apply x).comp continuous_subtype_val).continuousAt
          (x := (1 : St M a))).preimage_mem_nhds ((isOpen_discrete {x}).mem_nhds rfl)
      obtain ⟨n, hn⟩ := h.exists_pow_mem g hW
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover _ h1 h2
      (Monotone.directed_le fun m n hmn g hg => hmono g m n hmn hg)
    exact ⟨n, fun g hg hga => hn (Set.mem_univ (⟨g, hg, hga⟩ : St M a))⟩
  · rintro ⟨hc, h⟩
    have := hT hc
    have := isCompact_iff_compactSpace.1 hc
    refine .of_pow_mem fun g W hW => ?_
    choose n hn using h
    obtain ⟨b, hb⟩ := exists_St_le hW
    refine ⟨(b.map n).sum, hb _ ⟨(g ^ _).2, ?_⟩⟩
    conv_rhs => rw [← List.map_id b]
    refine List.map_inj_left.2 fun x hx => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := n) hx))
    rw [hk, pow_add, pow_mul, Subgroup.coe_pow]
    exact Function.IsFixedPt.perm_pow (hn x g g.2.1 g.2.2) _

/-- `M` has a pro-`p` compact open subgroup if and only if some `M_(a)` is pro-`p`. -/
theorem exists_proP_iff {p : ℕ} {M : Subgroup PermN} (hM : IsClosed (M : Set PermN)) :
    (∃ V : Subgroup M, IsOpen (V : Set M) ∧ ProP p V) ↔ ∃ a, ProP p (St M a) := by
  constructor
  · rintro ⟨V, hV, h⟩
    obtain ⟨a, ha⟩ := exists_St_le (hV.mem_nhds V.one_mem)
    refine ⟨a, ?_⟩
    have := h.compact
    have : TDLC V := { }
    let i : St M a →* V := ((Subgroup.inclusion fun g hg => hg.1 : St M a →* M)).codRestrict V
      fun g => ha _ g.2
    refine h.of_isClosedEmbedding i ?_
    have h1 : IsClosedEmbedding fun g : St M a => (g : PermN) :=
      (isClosed_St hM a).isClosedEmbedding_subtypeVal
    have h2 : IsEmbedding fun v : V => ((v : M) : PermN) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact .of_comp h2 h1
  · rintro ⟨a, h⟩
    refine ⟨(St M a).subgroupOf M, ?_, ?_⟩
    · convert (isOpen_map_eq a a).preimage (continuous_subtype_val (p := (· ∈ M))) using 1
      ext g
      exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
    · have := h.compact
      have : TDLC (St M a) := { }
      exact h.of_surjective (Subgroup.subgroupOfEquivOfLe fun g hg => hg.1 :
        (St M a).subgroupOf M ≃* St M a).symm.toMonoidHom
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
        (Subgroup.subgroupOfEquivOfLe _).symm.surjective

section Amenability

variable {M : Subgroup PermN} {a : List ℕ}

/-- The orbit map `M / M_(a) → M a`. -/
def orbMap (M : Subgroup PermN) (a : List ℕ) : M ⧸ (St M a).subgroupOf M → List ℕ :=
  Quotient.lift (fun g : M => a.map g) fun g h hgh => by
    have h1 : (g : PermN)⁻¹ * h ∈ St M a :=
      (QuotientGroup.leftRel_apply (s := (St M a).subgroupOf M)).1 hgh
    calc a.map (g : PermN) = (a.map ((g : PermN)⁻¹ * h : PermN)).map (g : PermN) := by rw [h1.2]
      _ = a.map (h : PermN) := by rw [← map_mul, mul_inv_cancel_left]

theorem orbMap_injective : Function.Injective (orbMap M a) := by
  rintro ⟨g⟩ ⟨h⟩ H
  exact QuotientGroup.eq.2 (inv_mul_mem_St g.2 h.2 H)

theorem orbMap_smul (g : M) (x : M ⧸ (St M a).subgroupOf M) :
    orbMap M a (g • x) = (orbMap M a x).map g := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  exact map_mul _ _ _

/-- Condition `(∗)` in the proof of Lemma 9, with weights in `ℕ`. -/
def Folner (M : Subgroup PermN) (a : List ℕ) : Prop :=
  ∀ (n : ℕ) (T : Finset (List ℕ)), ∃ φ : List ℕ →₀ ℕ, φ ≠ 0 ∧ (∀ z ∈ φ.support, Maps M a z) ∧
    ∀ g ∈ M, a.map g ∈ T → (n + 1) * ∑ z ∈ φ.support, (φ z - φ (z.map g)) ≤ ∑ z ∈ φ.support, φ z

theorem amenable_iff_folner (hc : IsCompact (St M a : Set PermN)) : Amenable M ↔ Folner M a := by
  classical
  set U := (St M a).subgroupOf M with hUdef
  have hU : IsOpen (U : Set M) := by
    convert (isOpen_map_eq a a).preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext g
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
  have hUc : IsCompact (U : Set M) := by
    refine IsInducing.subtypeVal.isCompact_preimage' hc fun g hg => ?_
    exact ⟨⟨g, hg.1⟩, rfl⟩
  rw [amenable_iff hU hUc]
  constructor
  · intro h n T
    choose! g hg hgT using fun t (ht : Maps M a t) => ht
    obtain ⟨φ, h0, h1, h2⟩ := h.exists_nat (finOrb_of_compact hU hUc)
      (commensurated_of_compact_open hU hUc) n
      (T.image fun t => if ht : Maps M a t then ⟨g t, hg t ht⟩ else 1)
    let θ : M ⧸ U ↪ List ℕ := ⟨orbMap M a, orbMap_injective⟩
    have hs : ∀ f : List ℕ → ℕ, ∑ z ∈ (φ.embDomain θ).support, f z = ∑ x ∈ φ.support, f (θ x) :=
      fun f => by rw [Finsupp.support_embDomain, Finset.sum_map]
    refine ⟨φ.embDomain θ, by simpa using h0, fun z hz => ?_, fun k hk hkT => ?_⟩
    · rw [Finsupp.support_embDomain, Finset.mem_map] at hz
      obtain ⟨x, -, rfl⟩ := hz
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨k, k.2, rfl⟩
    · rw [hs, hs]
      have ht : Maps M a (a.map k) := ⟨k, hk, rfl⟩
      let g₀ : M := ⟨g _, hg _ ht⟩
      let k₀ : M := ⟨k, hk⟩
      have h3 := h2 g₀ (Finset.mem_image.2 ⟨_, hkT, dite_eq_left ht⟩)
      have hu : g₀⁻¹ * k₀ ∈ U := inv_mul_mem_St (hg _ ht) hk (hgT _ ht)
      have h4 : defect φ g₀ = ∑ x ∈ φ.support, (φ x - φ (k₀ • x)) := by
        rw [defect]
        refine (Finset.sum_equiv (MulAction.toPerm (g₀⁻¹ * k₀)) (fun x => ?_) fun x _ => ?_).symm
        · simp only [Finsupp.mem_support_iff, MulAction.toPerm_apply]
          rw [h1 _ hu]
        · rw [MulAction.toPerm_apply, h1 _ hu, smul_smul, mul_inv_cancel_left]
      rw [h4] at h3
      convert h3 using 3 with x _ x _
      · rw [Finsupp.embDomain_apply_self]
        have : (θ x).map k = θ (k₀ • x) := (orbMap_smul k₀ x).symm
        rw [this, Finsupp.embDomain_apply_self]
      · rw [Finsupp.embDomain_apply_self]
  · refine fun h => hasInvMean_of_nat fun n F => ?_
    obtain ⟨φ, h0, h1, h2⟩ := h n (F.image fun g : M => a.map (g : PermN))
    let ψ : M ⧸ U →₀ ℕ := φ.comapDomain (orbMap M a) orbMap_injective.injOn
    have hr : ∀ z ∈ φ.support, z ∈ Set.range (orbMap M a) := fun z hz => by
      obtain ⟨g, hg, hgz⟩ := h1 z hz
      exact ⟨((⟨g, hg⟩ : M) : M ⧸ U), hgz⟩
    have hs : ∀ f : List ℕ → ℕ, ∑ x ∈ ψ.support, f (orbMap M a x) = ∑ z ∈ φ.support, f z :=
      fun f => by
        rw [Finsupp.comapDomain_support]
        exact Finset.sum_preimage _ _ _ _ fun z hz hzr => absurd (hr z hz) hzr
    refine ⟨ψ, fun h3 => h0 ?_, fun g hg => ?_⟩
    · ext z
      by_contra hz
      obtain ⟨x, rfl⟩ := hr z (Finsupp.mem_support_iff.2 hz)
      exact hz (DFunLike.congr_fun h3 x)
    · have h3 := h2 g g.2 (Finset.mem_image_of_mem (fun g : M => a.map (g : PermN)) hg)
      rw [← hs, ← hs] at h3
      refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)) h3
      change φ _ - φ _ = _
      rw [orbMap_smul]

end Amenability

/-- The set `𝓜` of all `M ∈ 𝒞` that are amenable and have a pro-`p` compact open subgroup. -/
def MSet (p : ℕ) : Set ClosedSub :=
  {M | Amenable M.1 ∧ ∃ V : Subgroup M.1, IsOpen (V : Set M.1) ∧ ProP p V}

namespace ClosedSub

theorem measurable_bounded (a : List ℕ) : Measurable fun M : ClosedSub => Bounded M.1 a := by
  refine .forall fun x => .exists fun B => ?_
  have : IsClosed {g : PermN | a.map g = a → g x ≤ B} := by
    have h1 : {g : PermN | a.map g = a → g x ≤ B} =
        {g : PermN | a.map g = a}ᶜ ∪ {g : PermN | g x ≤ B} := by
      ext g; simp [imp_iff_not_or]
    rw [h1]
    exact (isOpen_map_eq a a).isClosed_compl.union
      ((isClosed_discrete (Set.Iic B)).preimage (PermN.continuous_apply x))
  exact measurable_forall_mem this

theorem measurable_folner (a : List ℕ) : Measurable fun M : ClosedSub => Folner M.1 a := by
  refine .forall fun n => .forall fun T => .exists fun φ => measurable_const.and (.and ?_ ?_)
  · exact .forall fun z => .forall fun _ => measurable_maps _ _
  · refine measurable_forall_mem (F := {g : PermN | a.map g ∈ T → (n + 1) * ∑ z ∈ φ.support,
      (φ z - φ (z.map g)) ≤ ∑ z ∈ φ.support, φ z}) ?_
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    refine PermN.mem_nhds_iff.2 ⟨a ++ φ.support.toList.flatten, fun h hh hc => hg fun hT => ?_⟩
    rw [List.map_append, List.map_append] at hh
    obtain ⟨h1, h2⟩ := List.append_inj hh (by simp)
    have h3 : ∀ z ∈ φ.support, z.map h = z.map g := fun z hz =>
      List.map_inj_left.2 fun x hx => List.map_inj_left.1 h2 x
        (List.mem_flatten.2 ⟨z, by simpa using hz, hx⟩)
    have h4 := hc (by rwa [h1])
    rwa [Finset.sum_congr rfl fun z hz => by rw [h3 z hz]] at h4

/-- Lemma 9. -/
theorem _root_.AmenableNonElementaryGroup.lemma_9 (p : ℕ) : MeasurableSet (MSet p) := by
  have h : MSet p = {M | ∃ a : List ℕ, (Bounded M.1 a ∧
      ∀ x, ∃ n : ℕ, ∀ g : PermN, g ∈ M.1 → a.map g = a → (g ^ p ^ n) x = x) ∧ Folner M.1 a} := by
    ext M
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := (exists_proP_iff M.2).1 h2
      have h3 := (proP_St_iff M.2).1 ha
      exact ⟨a, h3, (amenable_iff_folner ((isCompact_St_iff M.2).2 h3.1)).1 h1⟩
    · rintro ⟨a, h1, h2⟩
      exact ⟨(amenable_iff_folner ((isCompact_St_iff M.2).2 h1.1)).2 h2,
        (exists_proP_iff M.2).2 ⟨a, (proP_St_iff M.2).2 h1⟩⟩
  rw [h, measurableSet_setOfPred]
  refine .exists fun a => ((measurable_bounded a).and (.forall fun x => .exists fun n => ?_)).and
    (measurable_folner a)
  refine measurable_forall_mem (F := {g : PermN | a.map g = a → (g ^ p ^ n) x = x}) ?_
  have h1 : {g : PermN | a.map g = a → (g ^ p ^ n) x = x} =
      {g : PermN | a.map g = a}ᶜ ∪ {g : PermN | (g ^ p ^ n) x = x} := by
    ext g; simp [imp_iff_not_or]
  rw [h1]
  exact (isOpen_map_eq a a).isClosed_compl.union
    ((isClosed_discrete {x}).preimage ((PermN.continuous_apply x).comp (continuous_pow _)))

end ClosedSub

section Prec

open Relation

/-- The relation `M' ≺ M`: `M'` is nontrivial and it is contained in `Res O` for a compactly generated
open subgroup `O` of `M`. -/
def Prec (M' M : Subgroup PermN) : Prop :=
  M' ≠ ⊥ ∧ ∃ O : Subgroup PermN, O ≤ M ∧ IsOpen (O.subgroupOf M : Set M) ∧ CG O ∧
    M' ≤ (Res O).map O.subtype

variable {O M M' : Subgroup PermN}

theorem isOpen_subgroupOf_iff (hO : IsClosed (O : Set PermN)) :
    IsOpen (O.subgroupOf M : Set M) ↔
      ∃ a, ∀ b c, Maps M (a ++ b) (a ++ c) → Maps O (a ++ b) (a ++ c) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_St_le (h.mem_nhds (O.subgroupOf M).one_mem)
    refine ⟨a, fun b c ⟨g, hg, hgb⟩ => ⟨g, ?_, hgb⟩⟩
    rw [List.map_append] at hgb
    exact ha ⟨g, hg⟩ ⟨hg, (List.append_inj hgb (by simp)).1⟩
  · rintro ⟨a, ha⟩
    have h1 : St M a ≤ O := by
      refine ClosedSub.le_of_maps hO fun b c ⟨g, hg, hgb⟩ => ?_
      obtain ⟨k, hk, hkb⟩ := ha b c ⟨g, hg.1, by rw [List.map_append, hg.2, hgb]⟩
      rw [List.map_append] at hkb
      exact ⟨k, hk, (List.append_inj hkb (by simp)).2⟩
    refine Subgroup.isOpen_mono (H₁ := (St M a).subgroupOf M) (fun g hg => h1 hg) ?_
    convert (isOpen_map_eq a a).preimage (continuous_subtype_val (p := (· ∈ M))) using 1
    ext g
    exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

/-- A step in the Cayley–Abels graph on the orbit of `a`. -/
def CayStep (O : Subgroup PermN) (a : List ℕ) (Z : Finset (List ℕ)) (y y' : List ℕ) : Prop :=
  ∃ z ∈ Z, Maps O a z ∧ Maps O (a ++ z) (y ++ y')

theorem cg_iff (hc : IsCompact (St O a : Set PermN)) :
    CG O ↔ ∃ Z : Finset (List ℕ), ∀ c, Maps O a c → ReflTransGen (CayStep O a Z) a c := by
  classical
  constructor
  · rintro ⟨C, hC, hCO⟩
    have hU : IsOpen ((St O a).subgroupOf O : Set O) := by
      convert (isOpen_map_eq a a).preimage (continuous_subtype_val (p := (· ∈ O))) using 1
      ext g
      exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩
    have hfin : ((fun g : O => a.map (g : PermN)) '' (C ∪ C⁻¹)).Finite := by
      have := (finite_image_mk hU (hC.union hC.inv)).image (orbMap O a)
      rwa [Set.image_image] at this
    refine ⟨hfin.toFinset, ?_⟩
    have key : ∀ g : O, ReflTransGen (CayStep O a hfin.toFinset) a (a.map (g : PermN)) := by
      intro g
      have hg : g ∈ Subgroup.closure C := by rw [hCO]; trivial
      have hstep : ∀ (x y : O), y ∈ C ∪ C⁻¹ → ReflTransGen (CayStep O a hfin.toFinset) a
          (a.map (x : PermN)) → ReflTransGen (CayStep O a hfin.toFinset) a
            (a.map ((x * y : O) : PermN)) := fun x y hy hx => by
        refine hx.tail ⟨a.map (y : PermN), hfin.mem_toFinset.2 ⟨y, hy, rfl⟩, ⟨y, y.2, rfl⟩,
          x, x.2, ?_⟩
        rw [List.map_append, Subgroup.coe_mul, map_mul]
      induction hg using Subgroup.closure_induction_right with
      | one => simpa using ReflTransGen.refl
      | mul_right x hx y hy ih => exact hstep x y (.inl hy) ih
      | mul_inv_cancel x hx y hy ih => exact hstep x y⁻¹ (.inr (by simpa using hy)) ih
    rintro c ⟨g, hg, rfl⟩
    exact key ⟨g, hg⟩
  · rintro ⟨Z, hZ⟩
    choose! h hh hhz using fun z (hz : Maps O a z) => hz
    let D : Set O := {k | (k : PermN) ∈ St O a} ∪
      ((Z : Set (List ℕ)) ∩ {z | Maps O a z}).image fun z =>
        if hz : Maps O a z then ⟨h z, hh z hz⟩ else 1
    have hD1 : IsCompact {k : O | (k : PermN) ∈ St O a} :=
      IsInducing.subtypeVal.isCompact_preimage' hc fun g hg => ⟨⟨g, hg.1⟩, rfl⟩
    refine ⟨D, hD1.union ((Z.finite_toSet.inter_of_left _).image _).isCompact, ?_⟩
    have key : ∀ c, ReflTransGen (CayStep O a Z) a c → ∃ g ∈ Subgroup.closure D,
        a.map ((g : O) : PermN) = c := by
      intro c hc
      induction hc with
      | refl => exact ⟨1, one_mem _, by simp⟩
      | tail _ hs ih =>
        obtain ⟨g', hg', rfl⟩ := ih
        obtain ⟨z, hz, hmz, g, hg, hgz⟩ := hs
        rw [List.map_append] at hgz
        obtain ⟨h1, h2⟩ := List.append_inj hgz (by simp)
        let u : O := ⟨g'⁻¹ * g, (inv_mul_mem_St g'.2 hg h1.symm).1⟩
        have hu : u ∈ Subgroup.closure D := Subgroup.subset_closure (.inl
          (inv_mul_mem_St g'.2 hg h1.symm))
        let k : O := ⟨h z, hh z hmz⟩
        have hk : k ∈ Subgroup.closure D :=
          Subgroup.subset_closure (.inr ⟨z, ⟨hz, hmz⟩, dite_eq_left hmz⟩)
        refine ⟨g' * (u * k), mul_mem hg' (mul_mem hu hk), ?_⟩
        rw [← h2, ← hhz z hmz, ← map_mul]
        congr 2
        change (g' : PermN) * ((g' : PermN)⁻¹ * g * h z) = _
        group
    rw [eq_top_iff]
    intro g _
    obtain ⟨k, hk, hkg⟩ := key _ (hZ (a.map (g : PermN)) ⟨g, g.2, rfl⟩)
    have h1 : k⁻¹ * g ∈ Subgroup.closure D :=
      Subgroup.subset_closure (.inl (inv_mul_mem_St k.2 g.2 hkg))
    simpa using mul_mem hk h1

/-- `y'` is the image of `y` under an element of `O` that fixes a list in the `O`-orbit of `b`.  So it
is in a conjugate of the stabiliser `O_(b)`. -/
def ResStep (O : Subgroup PermN) (b y y' : List ℕ) : Prop :=
  ∃ w, Maps O b w ∧ Maps O (w ++ y) (w ++ y')

theorem ResStep.symm {b y y' : List ℕ} (h : ResStep O b y y') : ResStep O b y' y := by
  obtain ⟨w, hw, g, hg, h⟩ := h
  refine ⟨w, hw, g⁻¹, O.inv_mem hg, ?_⟩
  rw [← h, ← map_mul, inv_mul_cancel]; simp

/-- The subgroup `N_b` of `O` generated by the conjugates of the stabiliser of `b`. -/
def nst (O : Subgroup PermN) (b : List ℕ) : Subgroup O :=
  Subgroup.normalClosure {k : O | b.map (k : PermN) = b}

theorem reach_nst {b : List ℕ} {n : O} (hn : n ∈ nst O b) :
    ∀ y : List ℕ, ReflTransGen (ResStep O b) y (y.map (n : PermN)) := by
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, hkx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨h, rfl⟩ := isConj_iff.1 hkx
    refine fun y => .single ⟨b.map (h : PermN), ⟨h, h.2, rfl⟩, (h * k * h⁻¹ : O),
      (h * k * h⁻¹ : O).2, ?_⟩
    rw [List.map_append, ← map_mul]
    congr 1
    have h1 : ((h * k * h⁻¹ : O) : PermN) * h = h * k := by push_cast; group
    rw [h1, map_mul, show b.map (k : PermN) = b from hk]
  | one => exact fun y => by simpa using ReflTransGen.refl
  | mul x y _ _ hx hy =>
    intro z
    rw [Subgroup.coe_mul, map_mul]
    exact (hy z).trans (hx _)
  | inv x _ hx =>
    intro z
    have h1 := hx (z.map ((x⁻¹ : O) : PermN))
    have h2 : (z.map ((x⁻¹ : O) : PermN)).map (x : PermN) = z := by
      rw [← map_mul, Subgroup.coe_inv, mul_inv_cancel]; simp
    rw [h2] at h1
    have : Std.Symm (ResStep O b) := ⟨fun _ _ => ResStep.symm⟩
    exact (ReflTransGen.stdSymm (r := ResStep O b)).symm _ _ h1

theorem exists_nst_of_reach {b c : List ℕ} (h : ReflTransGen (ResStep O b) b c) :
    ∃ n ∈ nst O b, b.map ((n : O) : PermN) = c := by
  induction h with
  | refl => exact ⟨1, one_mem _, by simp⟩
  | tail _ hs ih =>
    obtain ⟨n, hn, rfl⟩ := ih
    obtain ⟨_, ⟨h, hh, rfl⟩, s, hs, hsw⟩ := hs
    rw [List.map_append] at hsw
    obtain ⟨h1, h2⟩ := List.append_inj hsw (by simp)
    let h' : O := ⟨h, hh⟩
    let s' : O := ⟨s, hs⟩
    refine ⟨s' * n, mul_mem ?_ hn, by rw [← h2, ← map_mul]; rfl⟩
    have h3 : h'⁻¹ * s' * h' ∈ nst O b := by
      refine Subgroup.subset_normalClosure ?_
      change b.map (h⁻¹ * s * h : PermN) = b
      rw [mul_assoc, map_mul, map_mul, h1, ← map_mul, inv_mul_cancel]; simp
    have := (Subgroup.normalClosure_normal (s := {k : O | b.map (k : PermN) = b})).conj_mem _ h3 h'
    have h4 : h' * (h'⁻¹ * s' * h') * h'⁻¹ = s' := by group
    rwa [h4] at this

theorem le_res_iff (hO : IsClosed (O : Set PermN)) : M' ≤ (Res O).map O.subtype ↔
    ∀ b c, Maps M' b c → ReflTransGen (ResStep O b) b c := by
  constructor
  · rintro h b c ⟨g, hg, rfl⟩
    obtain ⟨g', hg', rfl⟩ := h hg
    refine reach_nst (mem_res.1 hg' (nst O b) Subgroup.normalClosure_normal ?_) b
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine mem_of_superset ?_ Subgroup.subset_normalClosure
    exact ((isOpen_map_eq b b).preimage (continuous_subtype_val (p := (· ∈ O)))).mem_nhds (by simp)
  · intro h g hg
    have h1 : ∀ b, ∃ n ∈ nst O b, b.map ((n : O) : PermN) = b.map g := fun b =>
      exists_nst_of_reach (h b _ ⟨g, hg, rfl⟩)
    have hgO : g ∈ O := by
      change g ∈ (O : Set PermN)
      rw [← hO.closure_eq, mem_closure_iff_nhds]
      intro W hW
      obtain ⟨b, hb⟩ := PermN.mem_nhds_iff.1 hW
      obtain ⟨n, -, hn⟩ := h1 b
      exact ⟨n, hb n hn, n.2⟩
    refine ⟨⟨g, hgO⟩, mem_res.2 fun N hN hNo => ?_, rfl⟩
    obtain ⟨b, hb⟩ := exists_St_le (hNo.mem_nhds N.one_mem)
    obtain ⟨n, hn, hng⟩ := h1 b
    have h2 : n ∈ N := Subgroup.normalClosure_le_normal (fun k hk => hb k ⟨k.2, hk⟩) hn
    have h3 : n⁻¹ * ⟨g, hgO⟩ ∈ N := hb _ (inv_mul_mem_St n.2 hgO hng)
    simpa using N.mul_mem h2 h3

theorem measurable_reflTransGen {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {R : Ω → α → α → Prop} (hR : ∀ x y, Measurable fun ω => R ω x y) (x y : α) :
    Measurable fun ω => ReflTransGen (R ω) x y := by
  let P : ℕ → Ω → α → Prop := fun n => Nat.rec (fun _ z => x = z) (fun _ Q ω z => ∃ w, Q ω w ∧ R ω w z) n
  have hP : ∀ n z, Measurable fun ω => P n ω z := by
    intro n
    induction n with
    | zero => exact fun z => measurable_const
    | succ n ih => exact fun z => .exists fun w => (ih w).and (hR w z)
  have h : (fun ω => ReflTransGen (R ω) x y) = fun ω => ∃ n, P n ω y := by
    funext ω
    have h2 : ∀ n z, P n ω z → ReflTransGen (R ω) x z := by
      intro n
      induction n with
      | zero => intro z hz; rw [show x = z from hz]
      | succ n ih => exact fun z ⟨w, hw, hs⟩ => (ih w hw).tail hs
    refine propext ⟨fun h => ?_, fun ⟨n, hn⟩ => h2 n y hn⟩
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hn, hs⟩
  rw [h]
  exact .exists fun n => hP n y

theorem St_mono (h : O ≤ M) (a : List ℕ) : St O a ≤ St M a := fun _ hg => ⟨h hg.1, hg.2⟩

/-- Lemma 10: the relation `≺` is an analytic subset of `𝓜 × 𝓜`, for every Polish topology on `𝒞` that
generates the Effros Borel structure. -/
theorem lemma_10 (p : ℕ) [TopologicalSpace ClosedSub] [PolishSpace ClosedSub]
    [BorelSpace ClosedSub] :
    AnalyticSet {z : ClosedSub × ClosedSub | z.1 ∈ MSet p ∧ z.2 ∈ MSet p ∧ Prec z.1.1 z.2.1} := by
  let S : Set ((ClosedSub × ClosedSub) × ClosedSub) :=
    {w | (w.1.1 ∈ MSet p ∧ w.1.2 ∈ MSet p) ∧ (∃ b c, b ≠ c ∧ Maps w.1.1.1 b c) ∧
      (∀ b c, Maps w.2.1 b c → Maps w.1.2.1 b c) ∧
      (∃ a, ∀ b c, Maps w.1.2.1 (a ++ b) (a ++ c) → Maps w.2.1 (a ++ b) (a ++ c)) ∧
      (∃ a, Bounded w.2.1 a ∧ ∃ Z : Finset (List ℕ), ∀ c, Maps w.2.1 a c →
        ReflTransGen (CayStep w.2.1 a Z) a c) ∧
      ∀ b c, Maps w.1.1.1 b c → ReflTransGen (ResStep w.2.1 b) b c}
  have hS : MeasurableSet S := by
    have m1 : ∀ b c, Measurable fun w : (ClosedSub × ClosedSub) × ClosedSub => Maps w.1.1.1 b c :=
      fun b c => (ClosedSub.measurable_maps b c).comp (measurable_fst.comp measurable_fst)
    have m2 : ∀ b c, Measurable fun w : (ClosedSub × ClosedSub) × ClosedSub => Maps w.1.2.1 b c :=
      fun b c => (ClosedSub.measurable_maps b c).comp (measurable_snd.comp measurable_fst)
    have m3 : ∀ b c, Measurable fun w : (ClosedSub × ClosedSub) × ClosedSub => Maps w.2.1 b c :=
      fun b c => (ClosedSub.measurable_maps b c).comp measurable_snd
    refine measurableSet_setOfPred.2 ?_
    refine .and (.and ?_ ?_) (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
    · exact measurableSet_setOfPred.1 ((lemma_9 p).preimage (measurable_fst.comp measurable_fst))
    · exact measurableSet_setOfPred.1 ((lemma_9 p).preimage (measurable_snd.comp measurable_fst))
    · exact .exists fun b => .exists fun c => measurable_const.and (m1 b c)
    · exact .forall fun b => .forall fun c => (m3 b c).imp (m2 b c)
    · exact .exists fun a => .forall fun b => .forall fun c => (m2 _ _).imp (m3 _ _)
    · refine .exists fun a => ((ClosedSub.measurable_bounded a).comp measurable_snd).and
        (.exists fun Z => .forall fun c => (m3 _ _).imp (measurable_reflTransGen (fun x y => ?_) _ _))
      exact .exists fun z => measurable_const.and ((m3 _ _).and (m3 _ _))
    · refine .forall fun b => .forall fun c => (m1 _ _).imp
        (measurable_reflTransGen (fun x y => ?_) _ _)
      exact .exists fun z => (m3 _ _).and (m3 _ _)
  have h : {z : ClosedSub × ClosedSub | z.1 ∈ MSet p ∧ z.2 ∈ MSet p ∧ Prec z.1.1 z.2.1} =
      Prod.fst '' S := by
    ext ⟨M', M⟩
    constructor
    · rintro ⟨h1, h2, hne, O, hOM, hOo, hOc, hR⟩
      have hO : IsClosed (O : Set PermN) := by
        have h3 := (Subgroup.isClosed_of_isOpen _ hOo).trans M.2
        convert h3
        ext g
        exact ⟨fun hg => ⟨⟨g, hOM hg⟩, hg, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact hg⟩
      obtain ⟨a, ha⟩ := (exists_proP_iff M.2).1 h2.2
      have h3 : IsCompact (St O a : Set PermN) :=
        ((isCompact_St_iff M.2).2 ((proP_St_iff M.2).1 ha).1).of_isClosed_subset (isClosed_St hO a)
          (St_mono hOM a)
      refine ⟨((M', M), ⟨O, hO⟩), ⟨⟨h1, h2⟩, ?_, ?_, (isOpen_subgroupOf_iff hO).1 hOo,
        ⟨a, (isCompact_St_iff hO).1 h3, (cg_iff h3).1 hOc⟩, (le_res_iff hO).1 hR⟩, rfl⟩
      · obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
        obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
          by_contra h4
          push Not at h4
          exact hg1 (Subtype.ext (Equiv.ext h4))
        exact ⟨[x], [g x], by simpa using hx.symm, g, hg, rfl⟩
      · rintro b c ⟨g, hg, h4⟩
        exact ⟨g, hOM hg, h4⟩
    · rintro ⟨⟨⟨M', M⟩, O⟩, ⟨⟨h1, h2⟩, ⟨b, c, hbc, g, hg, hgb⟩, h3, h4, ⟨a, ha, h5⟩, h6⟩, h7⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
      refine ⟨h1, h2, fun h => hbc ?_, O.1, ClosedSub.le_of_maps M.2 h3,
        (isOpen_subgroupOf_iff O.2).2 h4, (cg_iff ((isCompact_St_iff O.2).2 ha)).2 h5,
        (le_res_iff O.2).2 h6⟩
      change M'.1 = ⊥ at h
      change g ∈ M'.1 at hg
      rw [h, Subgroup.mem_bot] at hg
      rw [← hgb, hg]; simp
  rw [h]
  exact hS.analyticSet_image measurable_fst

end Prec

end AmenableNonElementaryGroup
