import Conjectures.PeriodicDecompositionAbelianGroups.CompactQuotients
import Conjectures.PeriodicDecompositionAbelianGroups.Sufficiency
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Theorem 8: groups with the decomposition property

`CondC1` and `CondC2` are the conditions (c1) and (c2) of Theorem 8. Together with (a) and (b) each of
them implies the decomposition property for every number of steps.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

/-- Condition (c1): `A` has an open subgroup `U` isomorphic to `𝕋` or to the `p`-adic integers for a
prime `p`, and `A / U` has no subgroup isomorphic to `ℤ²`. -/
def CondC1 (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  ∃ U : AddSubgroup A, IsOpen (U : Set A) ∧
    (Nonempty (U ≃ₜ+ UnitAddCircle) ∨ ∃ (p : ℕ) (_ : Fact p.Prime), Nonempty (U ≃ₜ+ ℤ_[p])) ∧
    ¬ ∃ ψ : ℤ × ℤ →+ A ⧸ U, Function.Injective ψ

/-- Condition (c2): `A` is isomorphic to `ℝ × D` with a discrete torsion group `D`. -/
def CondC2 (A : Type u) [AddCommGroup A] [TopologicalSpace A] : Prop :=
  ∃ (D : Type u) (_ : AddCommGroup D) (_ : TopologicalSpace D) (_ : DiscreteTopology D),
    (∀ d : D, IsOfFinAddOrder d) ∧ Nonempty (A ≃ₜ+ ℝ × D)

variable {A : Type u} [AddCommGroup A]

/-- The quotient by `U` contains no copy of `ℤ²` if and only if two elements always have a
nontrivial integer combination in `U`. -/
lemma no_sq_iff {U : AddSubgroup A} : (¬ ∃ ψ : ℤ × ℤ →+ A ⧸ U, Function.Injective ψ) ↔
    ∀ a b : A, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • a + n • b ∈ U := by
  constructor
  · intro h a b
    by_contra hcon
    push Not at hcon
    let ψ₀ : ℤ × ℤ →+ A := (zmultiplesHom A a).coprod (zmultiplesHom A b)
    refine h ⟨(QuotientAddGroup.mk' U).comp ψ₀, (injective_iff_map_eq_zero _).2 ?_⟩
    rintro ⟨m, n⟩ hmn
    have h1 : m • a + n • b ∈ U := (QuotientAddGroup.eq_zero_iff (N := U) _).1 hmn
    by_contra hne
    refine hcon m n ?_ h1
    by_contra h2
    push Not at h2
    exact hne (Prod.ext h2.1 h2.2)
  · rintro h ⟨ψ, hψ⟩
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (ψ (1, 0))
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ψ (0, 1))
    obtain ⟨m, n, hmn, h1⟩ := h a b
    have h2 : ψ (m, n) = 0 := by
      have h3 : ((m, n) : ℤ × ℤ) = m • (1, 0) + n • (0, 1) := by simp
      rw [h3, map_add, map_zsmul, map_zsmul, ← ha, ← hb]
      exact (QuotientAddGroup.eq_zero_iff (N := U) _).2 h1
    have h3 := (injective_iff_map_eq_zero ψ).1 hψ _ h2
    rw [Prod.mk_eq_zero] at h3
    rcases hmn with h | h
    · exact h h3.1
    · exact h h3.2

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- An element with a nonzero multiple in a compact subgroup is compact. -/
lemma compactElt_of_zsmul_mem [LocallyCompactSpace A] {K : AddSubgroup A}
    (hK : IsCompact (K : Set A)) {a : A} {n : ℤ} (hn : n ≠ 0) (h : n • a ∈ K) : CompactElt a :=
  (compactElt_or_isolated a).resolve_right fun hi => hn (hi.eq_zero_of_mem hK h)

/-- The properties (P1) and (P2) for `B` give decompositions for steps in the open subgroup `B`. -/
lemma dec_of_open_subgroup {B : AddSubgroup A} (hB : IsOpen (B : Set A)) (h1 : P1 B) (h2 : P2 B)
    {l : List A} (hl : ∀ a ∈ l, a ∈ B) {f : A → ℝ} (hf : BC f) (hd : diffs l f = 0) : Dec l f := by
  let a : Fin l.length → B := fun j => ⟨l.get j, hl _ (l.get_mem j)⟩
  have h3 : UDec a := uDec_of_dec fun g hg hg' => (proposition11 h1 h2 l.length).dec (by simp) hg hg'
  have h4 := h3.glue hB hf
  have h5 : (List.ofFn fun j => (a j : A)) = l := List.ofFn_get l
  rw [h5] at h4
  exact h4 hd

/-- The dichotomy gives (P2) once commensurability up to a compact subgroup is known. -/
lemma commens_or_open [LocallyCompactSpace A] [T2Space A] (hD : ClosedDich A) {K : AddSubgroup A}
    (hK : IsCompact (K : Set A)) {a b : A} {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : m • a + n • b ∈ K) :
    Commens a b ∨ IsOpen ((AddSubgroup.closure {a, b}).topologicalClosure : Set A) := by
  let L := (AddSubgroup.closure {a, b}).topologicalClosure
  have hLcl : IsClosed (L : Set A) := AddSubgroup.isClosed_topologicalClosure _
  rcases hD L hLcl with hL | hL
  · left
    let c := m • a + n • b
    have hcL : c ∈ L := AddSubgroup.le_topologicalClosure _ (add_mem
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) m)
      (zsmul_mem (AddSubgroup.subset_closure (by simp)) n))
    have hfin : IsOfFinAddOrder c := by
      by_contra hc
      have h1 : IsCompact (Subtype.val ⁻¹' (K : Set A) : Set L) :=
        hLcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK
      have h2 := h1.finite_of_discrete
      refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => k • (⟨c, hcL⟩ : L)) ?_
        (fun k => ?_) h2
      · refine (injective_zsmul_iff_not_isOfFinAddOrder).2 fun h3 => hc ?_
        exact (Subtype.val_injective.isOfFinAddOrder_iff (f := L.subtype)).2 h3
      · exact zsmul_mem h k
    obtain ⟨k, hk, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hfin
    refine ⟨k * m, -(k * n), mul_ne_zero (by omega) hm, neg_ne_zero.2 (mul_ne_zero (by omega) hn), ?_⟩
    rw [neg_smul, eq_neg_iff_add_eq_zero, mul_smul, mul_smul, ← smul_add, natCast_zsmul]
    exact h1
  · exact Or.inr hL

/-- The group `B` in case (c1) has the properties (P1) and (P2). -/
lemma c1_core [LocallyCompactSpace A] [T2Space A] (hD : ClosedDich A) {U : AddSubgroup A}
    (hUc : IsCompact (U : Set A)) {s : Set A} (hs : s.Finite)
    (hsU : U ⊔ AddSubgroup.closure s = ⊤)
    (hno : ∀ a b : A, ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ m • a + n • b ∈ U) : P1 A ∧ P2 A := by
  have hno' : ∀ a : A, ¬ CompactElt a → ∀ b, ∃ m n : ℤ, n ≠ 0 ∧ m • a + n • b ∈ U := by
    intro a ha b
    obtain ⟨m, n, hmn, h⟩ := hno a b
    refine ⟨m, n, fun hn => ?_, h⟩
    rw [hn, zero_smul, add_zero] at h
    exact ha (compactElt_of_zsmul_mem hUc (hmn.resolve_right (not_not.2 hn)) h)
  refine ⟨fun a ha => ⟨(compactElt_or_isolated a).resolve_left ha, ?_⟩, fun a b ha hb => ?_⟩
  · let N := U ⊔ AddSubgroup.zmultiples a
    have hfg : AddGroup.FG (A ⧸ N) := by
      refine (AddGroup.fg_iff).2 ⟨QuotientAddGroup.mk' N '' s, ?_, hs.image _⟩
      rw [← AddMonoidHom.map_closure, eq_top_iff]
      rintro q -
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨u, hu, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 (hsU ▸ AddSubgroup.mem_top x :
        x ∈ U ⊔ AddSubgroup.closure s)
      refine ⟨y, hy, QuotientAddGroup.eq.2 ?_⟩
      rw [show -y + (u + y) = u by abel]
      exact AddSubgroup.mem_sup_left hu
    have hfin : Finite (A ⧸ N) := by
      have : Module.Finite ℤ (A ⧸ N) := Module.Finite.iff_addGroup_fg.2 hfg
      refine Module.finite_of_fg_torsion _ fun q => ?_
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, n, hn, h⟩ := hno' a ha x
      refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
      refine (QuotientAddGroup.eq_zero_iff (N := N) (n • x)).2 ?_
      rw [show n • x = (m • a + n • x) + (-m) • a by rw [neg_smul]; abel]
      exact add_mem (AddSubgroup.mem_sup_left h)
        (AddSubgroup.mem_sup_right (zsmul_mem (AddSubgroup.mem_zmultiples a) _))
    refine ⟨range (Quotient.out : A ⧸ N → A) + (U : Set A), (finite_range _).isCompact.add hUc,
      fun x => ?_⟩
    have h1 : -(Quotient.out (x : A ⧸ N)) + x ∈ N := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨u, hu, _, ⟨n, rfl⟩, h2⟩ := AddSubgroup.mem_sup.1 h1
    refine ⟨n, _, ⟨(x : A ⧸ N), rfl⟩, u, hu, ?_⟩
    have h3 : u + n • a = -(Quotient.out (x : A ⧸ N)) + x := h2
    show Quotient.out (x : A ⧸ N) + u = x - n • a
    rw [eq_sub_iff_add_eq, add_assoc, h3]; abel
  · obtain ⟨m, n, hn, h⟩ := hno' a ha b
    refine commens_or_open hD hUc (fun hm => ?_) hn h
    rw [hm, zero_smul, zero_add] at h
    exact hb (compactElt_of_zsmul_mem hUc hn h)

/-- Case (c1) of Theorem 8. -/
lemma dec_c1 [LocallyCompactSpace A] [T2Space A] (h : CondC1 A) {l : List A} {f : A → ℝ} (hf : BC f)
    (hd : diffs l f = 0) : Dec l f := by
  obtain ⟨U, hU, hiso, hno⟩ := h
  rw [no_sq_iff] at hno
  obtain ⟨hUc, hUD⟩ : IsCompact (U : Set A) ∧ ClosedDich U := by
    rcases hiso with ⟨⟨e⟩⟩ | ⟨p, hp, ⟨e⟩⟩
    · exact ⟨isCompact_iff_compactSpace.2 e.symm.toHomeomorph.compactSpace,
        closedDich_circle.of_openEmbedding (φ := (e.symm : UnitAddCircle →+ U))
          e.symm.toHomeomorph.isOpenEmbedding⟩
    · exact ⟨isCompact_iff_compactSpace.2 e.symm.toHomeomorph.compactSpace,
        (closedDich_padic p).of_openEmbedding (φ := (e.symm : ℤ_[p] →+ U))
          e.symm.toHomeomorph.isOpenEmbedding⟩
  let s : Set A := {a | a ∈ l}
  let B : AddSubgroup A := U ⊔ AddSubgroup.closure s
  have hUB : U ≤ B := le_sup_left
  have hB : IsOpen (B : Set A) := AddSubgroup.isOpen_mono hUB hU
  have hBs : s ⊆ B := fun a ha => AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ha)
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  let U' : AddSubgroup B := U.comap B.subtype
  have hUc' : IsCompact (U' : Set B) :=
    (B.isClosed_of_isOpen hB).isClosedEmbedding_subtypeVal.isCompact_preimage hUc
  have hDB : ClosedDich B := by
    refine hUD.of_openEmbedding (φ := AddSubgroup.inclusion hUB) ?_
    exact .of_continuous_injective_isOpenMap (continuous_inclusion hUB)
      (AddSubgroup.inclusion_injective hUB) (hU.isOpenMap_inclusion hUB)
  have hgen : U' ⊔ AddSubgroup.closure (Subtype.val ⁻¹' s : Set B) = ⊤ := by
    apply AddSubgroup.map_injective B.subtype_injective
    rw [AddSubgroup.map_sup, AddMonoidHom.map_closure, AddSubgroup.map_comap_eq, B.range_subtype]
    have h1 : B.subtype '' (Subtype.val ⁻¹' s) = s := by
      show Subtype.val '' (Subtype.val ⁻¹' s) = s
      rw [image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 hBs
    rw [h1, inf_eq_right.2 hUB, ← AddMonoidHom.range_eq_map, B.range_subtype]
  obtain ⟨h1, h2⟩ := c1_core hDB hUc' (l.finite_toSet.preimage Subtype.val_injective.injOn) hgen
    fun a b => by
      obtain ⟨m, n, hmn, h⟩ := hno a b
      exact ⟨m, n, hmn, h⟩
  exact dec_of_open_subgroup hB h1 h2 (fun a ha => hBs ha) hf hd

/-- The group `B` in case (c2) has the properties (P1) and (P2). -/
lemma c2_core [LocallyCompactSpace A] [T2Space A] {φ : ℝ →+ A} (hφ : IsOpenEmbedding φ) {r : A →+ ℝ}
    (hr : ∀ t, r (φ t) = t) (hk : (r.ker : Set A).Finite) : P1 A ∧ P2 A := by
  have hr0 : ∀ a, ¬ CompactElt a → r a ≠ 0 := fun a ha h =>
    ha (compactElt_of_zsmul_mem hk.isCompact one_ne_zero (by simpa using h))
  have hker : ∀ x, x - φ (r x) ∈ r.ker := fun x => by
    rw [AddMonoidHom.mem_ker, map_sub, hr, sub_self]
  refine ⟨fun a ha => ⟨(compactElt_or_isolated a).resolve_left ha, ?_⟩, fun a b ha hb => ?_⟩
  · have h0 := hr0 a ha
    refine ⟨φ '' Icc (-|r a|) |r a| + (r.ker : Set A),
      (isCompact_Icc.image hφ.continuous).add hk.isCompact, fun x => ⟨⌊r x / r a⌋, ?_⟩⟩
    refine ⟨_, ⟨r (x - ⌊r x / r a⌋ • a), ?_, rfl⟩, _, hker _, add_sub_cancel _ _⟩
    have h1 : r (x - ⌊r x / r a⌋ • a) = Int.fract (r x / r a) * r a := by
      rw [map_sub, map_zsmul, zsmul_eq_mul, Int.fract, sub_mul, div_mul_cancel₀ _ h0]
    rw [h1, mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  · have ha0 := hr0 a ha
    have hb0 := hr0 b hb
    let L := (AddSubgroup.closure {a, b}).topologicalClosure
    rcases closedDich_real.of_openEmbedding hφ L (AddSubgroup.isClosed_topologicalClosure _) with h | h
    · left
      have : Finite r.ker := hk
      let m := Nat.card r.ker
      have hm : 0 < m := Nat.card_pos
      have hmk : ∀ x, m • x = φ (r (m • x)) := fun x => by
        have h1 : m • (⟨_, hker x⟩ : r.ker) = 0 := card_nsmul_eq_zero'
        have h2 : m • (x - φ (r x)) = 0 := congrArg Subtype.val h1
        rw [smul_sub, sub_eq_zero] at h2
        rw [map_nsmul, map_nsmul]; exact h2
      let M : AddSubgroup ℝ := L.comap φ
      have hMd : DiscreteTopology M := by
        let i : M → L := fun x => ⟨φ x, x.2⟩
        have hi : Continuous i := (hφ.continuous.comp continuous_subtype_val).subtype_mk _
        exact DiscreteTopology.of_continuous_injective hi fun x y hxy =>
          Subtype.ext (hφ.injective (Subtype.mk.inj hxy))
      have hMc : ¬ Dense (M : Set ℝ) := by
        intro hd
        have h1 : (M : Set ℝ) = univ := by
          rw [← hd.closure_eq]; exact (AddSubgroup.isClosed_of_discreteTopology).closure_eq.symm
        have h2 : M = ⊤ := SetLike.coe_injective h1
        rw [h2] at hMd
        have h3 : DiscreteTopology ℝ :=
          DiscreteTopology.of_continuous_injective (f := fun x : ℝ => (⟨x, trivial⟩ : (⊤ : AddSubgroup ℝ)))
            (by fun_prop) fun x y hxy => Subtype.mk.inj hxy
        exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)
      obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1
        ((AddSubgroup.dense_or_isCyclic M).resolve_left hMc)
      have hmem : ∀ x ∈ ({a, b} : Set A), r (m • x) ∈ M := fun x hx => by
        show φ (r (m • x)) ∈ L
        rw [← hmk]
        exact nsmul_mem (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure hx)) m
      have h1 := hmem a (by simp)
      have h2 := hmem b (by simp)
      rw [← hg] at h1 h2
      obtain ⟨k, hk1⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [zero_smul, map_nsmul, nsmul_eq_mul] at hk1
        exact mul_ne_zero hm0 ha0 hk1.symm
      have hj0 : j ≠ 0 := by
        rintro rfl
        rw [zero_smul, map_nsmul, nsmul_eq_mul] at hj
        exact mul_ne_zero hm0 hb0 hj.symm
      refine ⟨j * m, k * m, mul_ne_zero hj0 (by omega), mul_ne_zero hk0 (by omega), ?_⟩
      rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hmk a, hmk b, ← hk1, ← hj, ← map_zsmul,
        ← map_zsmul, smul_smul, smul_smul, mul_comm]
    · exact Or.inr h

/-- Case (c2) of Theorem 8. -/
lemma dec_c2 [LocallyCompactSpace A] [T2Space A] (h : CondC2 A) {l : List A} {f : A → ℝ} (hf : BC f)
    (hd : diffs l f = 0) : Dec l f := by
  obtain ⟨D, _, _, _, htor, ⟨e⟩⟩ := h
  let s : Set D := (fun a => (e a).2) '' {a | a ∈ l}
  have hs : s.Finite := l.finite_toSet.image _
  let D₀ := AddSubgroup.closure s
  have hD₀ : Finite D₀ := by
    have : Module.Finite ℤ D₀ := by
      have := hs.to_subtype
      exact Module.Finite.iff_addGroup_fg.2 (AddGroup.closure_finite_fg s)
    refine Module.finite_of_fg_torsion _ fun x => ?_
    obtain ⟨n, hn, h1⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (htor x)
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, Subtype.ext ?_⟩
    show (n : ℤ) • (x : D) = 0
    rw [natCast_zsmul]; exact h1
  let q : A →+ D := (AddMonoidHom.snd ℝ D).comp (e : A →+ ℝ × D)
  have hq : Continuous q := continuous_snd.comp e.continuous
  let B : AddSubgroup A := D₀.comap q
  have hB : IsOpen (B : Set A) := (isOpen_discrete (D₀ : Set D)).preimage hq
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have hφB : ∀ t : ℝ, e.symm (t, 0) ∈ B := fun t => by
    show (e (e.symm (t, 0))).2 ∈ D₀
    rw [e.apply_symm_apply]; exact zero_mem _
  let φ : ℝ →+ B := AddMonoidHom.codRestrict ((e.symm : ℝ × D →+ A).comp (AddMonoidHom.inl ℝ D)) B hφB
  let r : B →+ ℝ := ((AddMonoidHom.fst ℝ D).comp (e : A →+ ℝ × D)).comp B.subtype
  have hr : ∀ t, r (φ t) = t := fun t => by
    show (e (e.symm (t, 0))).1 = t
    rw [e.apply_symm_apply]
  have hrc : Continuous r := (continuous_fst.comp e.continuous).comp continuous_subtype_val
  have hφc : Continuous φ :=
    (e.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const)).subtype_mk _
  have hφ : IsOpenEmbedding φ := by
    refine ⟨IsEmbedding.of_leftInverse hr hrc hφc, ?_⟩
    have h1 : range φ = {x : B | q x = 0} := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        show (e (e.symm (t, 0))).2 = 0
        rw [e.apply_symm_apply]
      · intro hx
        refine ⟨r x, Subtype.ext ?_⟩
        show e.symm ((e (x : A)).1, 0) = x
        rw [e.symm_apply_eq]
        exact Prod.ext rfl (show (0 : D) = (e (x : A)).2 from (show (e (x : A)).2 = 0 from hx).symm)
    rw [h1]
    exact (isOpen_discrete ({0} : Set D)).preimage (hq.comp continuous_subtype_val)
  have hk : (r.ker : Set B).Finite := by
    refine Set.Finite.of_injOn (f := fun x : B => q x) (t := (D₀ : Set D)) (fun x _ => x.2) ?_
      (toFinite _)
    intro x hx y hy hxy
    refine Subtype.ext (e.injective (Prod.ext ?_ hxy))
    exact (show r x = 0 from hx).trans (show r y = 0 from hy).symm
  obtain ⟨h1, h2⟩ := c2_core hφ hr hk
  exact dec_of_open_subgroup hB h1 h2 (fun a ha => AddSubgroup.subset_closure ⟨a, ha, rfl⟩) hf hd

/-- **Theorem 8**, (iii) implies (i). -/
theorem decompositionProperty_of_cond [LocallyCompactSpace A] [T2Space A]
    (h : CondA A ∨ CondB A ∨ CondC1 A ∨ CondC2 A) (n : ℕ) : DecompositionProperty n A := by
  refine decompositionProperty_of_dec fun l _ f hf hd => ?_
  rcases h with h | h | h | h
  · exact dec_of_compactElt (fun a _ => h a) hf hd
  · exact dec_of_discrete (h.discrete l.finite_toSet) hf hd
  · exact dec_c1 h hf hd
  · exact dec_c2 h hf hd

end PeriodicDecompositionAbelianGroups
