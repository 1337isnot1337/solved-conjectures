import Conjectures.JointWordReindex

/-! A finite list of masses padded by zeros may be sorted by a permutation
of the slots. All grid residues then travel with their masses. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {x y : RankSpace} {n : ℕ}

theorem prefix_permutation (hx : ∀ i ≥ n, x i = 0) (hy : ∀ i ≥ n, y i = 0)
    (h : prefixParts x n = prefixParts y n) : ∃ σ : Perm ℕ, y ∘ σ = x := by
  let U := ↥(range n)
  let a : U → ℝ := fun u => x u
  let b : U → ℝ := fun u => y u
  have he (z : ℝ) :
      Fintype.card {u // a u = z} = Fintype.card {u // b u = z} := by
    have hh := congrArg (Multiset.countP (fun t => t = z)) h
    rw [prefixParts,prefixParts,Multiset.countP_map,Multiset.countP_map] at hh
    change (Finset.filter (fun i => x i = z) (range n)).card =
      (Finset.filter (fun i => y i = z) (range n)).card at hh
    rw [← Fintype.card_coe,← Fintype.card_coe] at hh
    have hc (f : RankSpace) : Fintype.card {u : U // f u = z} =
        Fintype.card ↥(Finset.filter (fun i => f i = z) (range n)) := by
      apply Fintype.card_congr
      exact ⟨fun u => ⟨u.val,mem_filter.mpr ⟨u.val.property,u.property⟩⟩,
        fun v => ⟨⟨v.val,(mem_filter.mp v.property).1⟩,(mem_filter.mp v.property).2⟩,
        fun _ => rfl,fun _ => rfl⟩
    exact (hc x).trans (hh.trans (hc y).symm)
  let E := fun z => Fintype.equivOfCardEq (he z)
  let σ : Perm U := Equiv.ofFiberEquiv E
  let e : U ≃ {i // i ∈ range n} := Equiv.refl _
  refine ⟨σ.extendDomain e,?_⟩
  funext i
  by_cases hi : i ∈ range n
  · rw [Function.comp_apply,Perm.extendDomain_apply_subtype _ _ hi]
    exact Equiv.ofFiberEquiv_map E ⟨i,hi⟩
  have hn := not_lt.mp (mt mem_range.mpr hi)
  rw [Function.comp_apply,Perm.extendDomain_apply_not_subtype _ _ hi,hx i hn,hy i hn]

theorem sort_slots (hx : ∀ i, 0 ≤ x i) (ht : ∀ i ≥ n, x i = 0) :
    ∃ σ : Perm ℕ, orderedParts (prefixParts x n) ∘ σ = x := by
  have hs : NonnegativeParts (prefixParts x n) := by
    intro t h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    exact hx i
  obtain ⟨_,_,hz,he,_⟩ := ordered_data hs
  have hc : (prefixParts x n).card = n := by simp [prefixParts]
  rw [hc] at hz he
  exact prefix_permutation ht hz he

end
end FerayNonpower.Joint
