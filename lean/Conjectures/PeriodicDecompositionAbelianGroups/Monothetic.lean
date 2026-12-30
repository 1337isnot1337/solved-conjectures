import Conjectures.PeriodicDecompositionAbelianGroups.Mean
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Compact elements and isolated subgroups

In a locally compact abelian group each element `a` is compact or generates an infinite discrete
subgroup (Hewitt and Ross, Theorem 9.1). `IsoHom E` says that the homomorphism `E` is injective with
discrete range.
-/

open Filter Topology Set Pointwise

namespace PeriodicDecompositionAbelianGroups

universe u

variable {A : Type u} [AddCommGroup A] [TopologicalSpace A]

/-- The homomorphism `E` is injective and its range is discrete: only `0` is mapped into some
neighbourhood of `0`. -/
def IsoHom {G : Type*} [AddCommGroup G] (E : G →+ A) : Prop :=
  ∃ V ∈ 𝓝 (0 : A), ∀ g, E g ∈ V → g = 0

/-- The element `a` generates an infinite discrete subgroup. -/
def Isolated (a : A) : Prop := ∃ V ∈ 𝓝 (0 : A), ∀ k : ℤ, k • a ∈ V → k = 0

lemma Isolated.isoHom {a : A} (h : Isolated a) : IsoHom (zmultiplesHom A a) := h

section IsoHom

variable {G : Type*} [AddCommGroup G] {E : G →+ A}

lemma IsoHom.injective (h : IsoHom E) : Function.Injective E := by
  obtain ⟨V, hV, h⟩ := h
  exact (injective_iff_map_eq_zero E).2 fun g hg => h g (hg ▸ mem_of_mem_nhds hV)

lemma IsoHom.discrete (h : IsoHom E) [IsTopologicalAddGroup A] : DiscreteTopology E.range := by
  obtain ⟨V, hV, h⟩ := h
  refine discreteTopology_of_isOpen_singleton_zero ?_
  obtain ⟨U, hUV, hU, h0⟩ := mem_nhds_iff.1 hV
  refine ⟨U, hU, ?_⟩
  ext ⟨x, g, rfl⟩
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hx; simp [h g (hUV hx)]
  · intro hx
    have : E g = 0 := congrArg Subtype.val hx
    rw [this]; exact h0

lemma IsoHom.isClosed (h : IsoHom E) [IsTopologicalAddGroup A] [T2Space A] :
    IsClosed (E.range : Set A) := by
  have := h.discrete
  exact AddSubgroup.isClosed_of_discreteTopology

lemma IsoHom.finite_preimage (h : IsoHom E) [IsTopologicalAddGroup A] {K : Set A}
    (hK : IsCompact K) : {g | E g ∈ K}.Finite := by
  obtain ⟨V, hV, h⟩ := h
  have h1 : Tendsto (fun p : A × A => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
    have : Continuous fun p : A × A => p.1 - p.2 := by fun_prop
    simpa using this.tendsto (0, 0)
  obtain ⟨W, hW, hWV⟩ := mem_nhds_prod_iff'.1 (h1 hV) |>.imp fun U h => h |>.imp fun W h => h
  obtain ⟨hWo, hW0, hWo', hW0', hsub⟩ := hWV
  let U := W ∩ hW
  have hU : IsOpen U := hWo.inter hWo'
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : A => (fun y => y - x) ⁻¹' U)
    (fun x => hU.preimage (continuous_id.sub continuous_const))
    (fun x _ => mem_iUnion.2 ⟨x, by simpa [U] using ⟨hW0, hW0'⟩⟩)
  have h2 : ∀ g, ∃ x, E g ∈ K → x ∈ t ∧ E g - x ∈ U := fun g => by
    by_cases hg : E g ∈ K
    · obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (ht hg)
      exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose r hr using h2
  refine Set.Finite.of_injOn (f := r) (t := t) (fun g hg => (hr g hg).1) ?_ t.finite_toSet
  intro g hg g' hg' hrr
  have h3 := (hr g hg).2
  have h4 := (hr g' hg').2
  rw [← hrr] at h4
  have h5 : (E g - r g, E g' - r g) ∈ W ×ˢ hW := ⟨h3.1, h4.2⟩
  have h6 := hsub h5
  simp only [mem_preimage, sub_sub_sub_cancel_right, ← map_sub] at h6
  exact sub_eq_zero.1 (h _ h6)

end IsoHom

variable [IsTopologicalAddGroup A]

/-- Hewitt and Ross, Theorem 9.1: an element of a locally compact abelian group is compact or
generates an infinite discrete subgroup. -/
theorem compactElt_or_isolated [LocallyCompactSpace A] (a : A) : CompactElt a ∨ Isolated a := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc, hi⟩ := hcon
  refine hc ?_
  unfold Isolated at hi
  push Not at hi
  -- arbitrarily large multiples that are close to zero
  have hlarge : ∀ V ∈ 𝓝 (0 : A), ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ k • a ∈ V := by
    intro V hV N
    have h1 : Tendsto (fun x : A => (N : ℤ) • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_zsmul (N : ℤ)).tendsto (0 : A)
    have h2 : Tendsto (fun x : A => (N : ℤ) • -x) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun x : A => -x) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : A)
      exact h1.comp this
    obtain ⟨k, hk, hk0⟩ := hi _ (Filter.inter_mem (h1 hV) (h2 hV))
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · refine ⟨N * m, Nat.le_mul_of_pos_right _ (by omega), ?_⟩
      rw [mul_nsmul']
      simpa using hk.1
    · refine ⟨N * m, Nat.le_mul_of_pos_right _ (by omega), ?_⟩
      rw [mul_nsmul']
      simpa using hk.2
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds (0 : A)
  let X := (AddSubgroup.zmultiples a).topologicalClosure
  have hXc : IsClosed (X : Set A) := AddSubgroup.isClosed_topologicalClosure _
  have haX : a ∈ X := AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples a)
  -- approximation of elements of `X` by positive multiples
  have happ : ∀ y ∈ X, ∀ O : Set A, IsOpen O → y ∈ O → ∃ k : ℕ, 1 ≤ k ∧ k • a ∈ O := by
    intro y hy O hO hyO
    obtain ⟨_, hz, l, rfl⟩ := mem_closure_iff.1 hy O hO hyO
    have h1 : Tendsto (fun x : A => l • a + x) (𝓝 0) (𝓝 (l • a)) := by
      have : Continuous fun x : A => l • a + x := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨k, hk, hk'⟩ := hlarge _ (h1 (hO.mem_nhds hz)) (l.natAbs + 1)
    refine ⟨(l + k).toNat, by omega, ?_⟩
    have h2 : ((l + k).toNat : ℤ) = l + k := Int.toNat_of_nonneg (by omega)
    rw [← natCast_zsmul, h2, add_zsmul, natCast_zsmul]
    exact hk'
  have hXU : IsCompact ((X : Set A) ∩ U) := hUc.inter_left hXc
  obtain ⟨t, ht⟩ := hXU.elim_finite_subcover
    (fun k : ℕ => (fun z => z - (k + 1) • a) ⁻¹' interior U)
    (fun k => isOpen_interior.preimage (continuous_id.sub continuous_const))
    (fun z hz => by
      obtain ⟨k, hk1, hk⟩ := happ z hz.1 ((fun w => z - w) ⁻¹' interior U)
        (isOpen_interior.preimage (continuous_const.sub continuous_id))
        (by simpa using mem_interior_iff_mem_nhds.2 hU)
      refine mem_iUnion.2 ⟨k - 1, ?_⟩
      rw [mem_preimage, Nat.sub_add_cancel hk1]; exact hk)
  let N := t.sup id
  have hbig : (X : Set A) ⊆ ⋃ n ∈ Finset.range (N + 2), (fun u => n • a - u) '' U := by
    intro y hy
    have hex : ∃ n : ℕ, 1 ≤ n ∧ n • a - y ∈ U := by
      obtain ⟨k, hk1, hk⟩ := happ y hy ((fun w => w - y) ⁻¹' interior U)
        (isOpen_interior.preimage (continuous_id.sub continuous_const))
        (by simpa using mem_interior_iff_mem_nhds.2 hU)
      exact ⟨k, hk1, interior_subset hk⟩
    classical
    obtain ⟨hn1, hnU⟩ := Nat.find_spec hex
    set n := Nat.find hex with hn
    have hz : n • a - y ∈ (X : Set A) ∩ U := ⟨sub_mem (nsmul_mem haX n) hy, hnU⟩
    obtain ⟨k, hkt, hk⟩ := mem_iUnion₂.1 (ht hz)
    have hkN : k ≤ N := Finset.le_sup (f := id) hkt
    have hnk : n ≤ k + 1 := by
      by_contra hlt
      push Not at hlt
      refine Nat.find_min hex (m := n - (k + 1)) (by omega) ⟨by omega, ?_⟩
      have h1 : (n - (k + 1)) • a - y = n • a - y - (k + 1) • a := by
        rw [sub_nsmul a hlt.le]; abel
      rw [h1]; exact interior_subset hk
    refine mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (by omega), n • a - y, hnU, by simp⟩
  refine IsCompact.of_isClosed_subset ?_ hXc hbig
  refine Finset.isCompact_biUnion _ fun n _ => hUc.image (by fun_prop)

end PeriodicDecompositionAbelianGroups
