import Conjectures.PeriodicDecompositionAbelianGroups.Structure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Real.Irrational

/-!
# Compact groups in which elements of infinite order generate open subgroups, I

If a compact abelian group `C` has a character onto the circle and each element of infinite order
generates a subgroup with open closure, then `C` has an open subgroup isomorphic to the circle.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

local notation "𝕋" => UnitAddCircle

/-- The circle has an element of infinite order. -/
lemma exists_circle_infinite_order : ∃ t : 𝕋, ¬ IsOfFinAddOrder t := by
  refine ⟨((√2 : ℝ) : 𝕋), fun h => ?_⟩
  obtain ⟨q, hq⟩ := AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.1 h
  exact irrational_sqrt_two ⟨q, by simpa using hq⟩

variable {C : Type u} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [CompactSpace C] [T2Space C]

/-- Each element of infinite order generates a subgroup with open closure. -/
def InfOpen (C : Type u) [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] : Prop :=
  ∀ c : C, ¬ IsOfFinAddOrder c → IsOpen ((AddSubgroup.zmultiples c).topologicalClosure : Set C)

omit [CompactSpace C] [T2Space C] in
lemma InfOpen.isOpen (h : InfOpen C) {L : AddSubgroup C} (hL : IsClosed (L : Set C)) {c : C}
    (hc : c ∈ L) (hci : ¬ IsOfFinAddOrder c) : IsOpen (L : Set C) := by
  have h1 : (AddSubgroup.zmultiples c).topologicalClosure ≤ L :=
    AddSubgroup.topologicalClosure_minimal _ (by simpa using hc) hL
  exact AddSubgroup.isOpen_mono h1 (h c hci)

omit [T2Space C] in
/-- Closed subgroups of infinite index have bounded exponent. -/
lemma InfOpen.exponent (h : InfOpen C) [T2Space C] {L : AddSubgroup C} (hL : IsClosed (L : Set C))
    (hi : ∀ m : ℕ, 0 < m → ∃ x : C, m • x ∉ L) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ L, N • x = 0 := by
  have hfin : ∀ x : L, IsOfFinAddOrder x := by
    intro x
    by_contra hx
    have ho := h.isOpen hL x.2 (c := (x : C)) (by
      rwa [← AddSubgroup.coe_subtype, Subtype.val_injective.isOfFinAddOrder_iff (f := L.subtype)])
    have : Finite (C ⧸ L) := AddSubgroup.quotient_finite_of_isOpen L ho
    obtain ⟨y, hy⟩ := hi (Nat.card (C ⧸ L)) Nat.card_pos
    refine hy ((QuotientAddGroup.eq_zero_iff _).1 ?_)
    rw [QuotientAddGroup.mk_nsmul]; exact card_nsmul_eq_zero'
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  obtain ⟨N, hN, h2⟩ := exists_exponent hfin
  exact ⟨N, hN, fun x hx => congrArg Subtype.val (h2 ⟨x, hx⟩)⟩

omit [CompactSpace C] [T2Space C] in
/-- An injective continuous homomorphism from a compact group whose image contains an element of
infinite order is an open embedding. -/
lemma InfOpen.isOpenEmbedding (h : InfOpen C) [T2Space C] {T : Type*} [AddCommGroup T]
    [TopologicalSpace T] [CompactSpace T] {φ : T →+ C} (hφ : Continuous φ)
    (hinj : Function.Injective φ) {t : T} (ht : ¬ IsOfFinAddOrder t) : IsOpenEmbedding φ := by
  have hc := hφ.isClosedEmbedding hinj
  refine ⟨hc.isEmbedding, ?_⟩
  exact h.isOpen (L := φ.range) hc.isClosed_range ⟨t, rfl⟩ (by rwa [hinj.isOfFinAddOrder_iff])

/-- The case of a character onto the circle. -/
theorem circle_case (h : InfOpen C) (γ : C →ₜ+ 𝕋) (hγ : Function.Surjective γ) :
    ∃ φ : 𝕋 →+ C, IsOpenEmbedding φ := by
  obtain ⟨t₀, ht₀⟩ := exists_circle_infinite_order
  have hγc : Continuous γ := γ.continuous_toFun
  let L : AddSubgroup C := (γ : C →+ 𝕋).ker
  have hL : IsClosed (L : Set C) := isClosed_singleton.preimage hγc
  obtain ⟨N, hN, hNL⟩ := h.exponent hL fun m hm => by
    obtain ⟨x, hx⟩ := hγ t₀
    refine ⟨x, fun hmx => ht₀ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩)⟩
    rw [← hx, ← map_nsmul]; exact hmx
  have hq : IsQuotientMap (γ : C →+ 𝕋) := hγc.isClosedMap.isQuotientMap hγc hγ
  obtain ⟨φ, hφ, hφγ⟩ := exists_section hq (N := N) fun x hx => hNL x hx
  have hγφ : ∀ t, γ (φ t) = N • t := fun t => by
    obtain ⟨x, rfl⟩ := hγ t
    have h1 := hφγ x
    rw [show φ (γ x) = N • x from h1, map_nsmul]
  let f : ℝ →+ C := φ.comp (QuotientAddGroup.mk' _)
  have hf : Continuous f := hφ.comp QuotientAddGroup.continuous_mk
  have hf1 : f 1 = 0 := by
    show φ ((1 : ℝ) : 𝕋) = 0
    rw [AddCircle.coe_period, map_zero]
  have hker : ¬ Dense (f.ker : Set ℝ) := by
    intro hd
    have hcl : IsClosed (f.ker : Set ℝ) := isClosed_singleton.preimage hf
    have h1 : (f.ker : Set ℝ) = univ := hcl.closure_eq ▸ hd.closure_eq
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t₀
    have h2 : φ t₀ = 0 := by
      rw [← hr]; exact (h1 ▸ mem_univ r : r ∈ (f.ker : Set ℝ))
    exact ht₀ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, by rw [← hγφ, h2, map_zero]⟩)
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1
    ((AddSubgroup.dense_or_isCyclic f.ker).resolve_left hker)
  replace hg := hg.symm
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : (1 : ℝ) ∈ f.ker := hf1
    rw [hg] at this; simp at this
  let f' : ℝ →+ C := f.comp (AddMonoidHom.mulRight g)
  have hf' : Continuous f' := hf.comp (continuous_id.mul continuous_const)
  have hker' : ∀ r, f' r = 0 ↔ r ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro r
    have h1 : f' r = 0 ↔ r * g ∈ f.ker := Iff.rfl
    rw [h1, hg, AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun k => ?_
    simp only [zsmul_eq_mul, mul_one, mul_left_inj' hg0]
  let ψ : 𝕋 →+ C := QuotientAddGroup.lift _ f' fun r hr => (hker' r).2 hr
  have hψ : Continuous ψ := hf'.quotient_lift _
  have hψi : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun t ht => ?_
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact (QuotientAddGroup.eq_zero_iff r).2 ((hker' r).1 ht)
  exact ⟨ψ, h.isOpenEmbedding hψ hψi ht₀⟩

omit [IsTopologicalAddGroup C] [T2Space C] in
/-- Otherwise each character has finite image. -/
lemma char_finite (γ : C →ₜ+ 𝕋) (hγ : ¬ Function.Surjective γ) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, n • γ x = 0 := by
  let R : AddSubgroup 𝕋 := (γ : C →+ 𝕋).range
  have hcl : IsClosed (R : Set 𝕋) := (isCompact_range γ.continuous_toFun).isClosed
  have hd : ¬ Dense (R : Set 𝕋) := fun hd => hγ fun t => by
    have h1 : (R : Set 𝕋) = univ := hcl.closure_eq ▸ hd.closure_eq
    exact (h1 ▸ mem_univ t : t ∈ (R : Set 𝕋))
  rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at hd
  push Not at hd
  obtain ⟨a, ha, hR⟩ := hd
  refine ⟨addOrderOf a, Nat.pos_of_ne_zero ha, fun x => ?_⟩
  have h1 : γ x ∈ AddSubgroup.zmultiples a := hR ▸ (⟨x, rfl⟩ : γ x ∈ R)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  rw [← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

end PeriodicDecompositionAbelianGroups
