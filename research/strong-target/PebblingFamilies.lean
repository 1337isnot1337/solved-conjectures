import StrongTarget
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Graph families covered by the common-neighbour hypothesis. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V}
open SimpleGraph

/-- A partition into at least two nonempty parts with all cross edges.
Edges inside the parts are unrestricted. -/
theorem common_join {ι : Type*} (f : V → ι) (two : ∃ a b, f a ≠ f b)
    (edges : ∀ x y, f x ≠ f y → G.Adj x y) : Common G := by
  intro u v w _ nv _ nw
  have ev : f u = f v := by_contra fun h => nv (edges u v h)
  have ew : f u = f w := by_contra fun h => nw (edges u w h)
  obtain ⟨a, b, ne⟩ := two
  have ex : ∃ z, f u ≠ f z := by
    by_cases e : f u = f a
    · exact ⟨b, e.symm ▸ ne⟩
    exact ⟨a, e⟩
  obtain ⟨z, uz⟩ := ex
  exact ⟨z, edges u z uz, edges v z (ev ▸ uz), edges w z (ew ▸ uz)⟩

theorem common_universal (r : V) (all : ∀ i, i ≠ r → G.Adj i r) : Common G := by
  intro u v w vu nv wu nw
  have ur : u ≠ r := by
    rintro rfl
    exact nv (all v vu).symm
  have vr : v ≠ r := by rintro rfl; exact nv (all u ur)
  have wr : w ≠ r := by rintro rfl; exact nw (all u ur)
  exact ⟨r, all u ur, all v vr, all w wr⟩

/-- In the complement, the open neighbourhoods of v and w overlap at u.
Their union with the neighbourhood of u already contains u, v and w. -/
theorem common_complement [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (c : ℕ)
    (deg : ∀ i, H.degree i ≤ c) (size : 3 * c ≤ Fintype.card V) : Common Hᶜ := by
  intro u v w vu nv wu nw
  have uv : H.Adj u v := by
    by_contra h
    exact nv ((H.compl_adj u v).mpr ⟨vu.symm, h⟩)
  have uw : H.Adj u w := by
    by_contra h
    exact nw ((H.compl_adj u w).mpr ⟨wu.symm, h⟩)
  let N := H.neighborFinset
  have hi (i : V) : #(N i) ≤ c := (H.card_neighborFinset_eq_degree i).le.trans (deg i)
  have meet : 0 < #(N v ∩ N w) :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr uv.symm,
      (H.mem_neighborFinset _ _).mpr uw.symm⟩⟩
  have lt : #(N u ∪ (N v ∪ N w)) < #(univ : Finset V) := by
    rw [card_univ]
    have := card_union_le (N u) (N v ∪ N w)
    have := card_union_add_card_inter (N v) (N w)
    have := hi u
    have := hi v
    have := hi w
    omega
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [N, mem_union, mem_neighborFinset, not_or] at hz
  refine ⟨z, (H.compl_adj u z).mpr ⟨?_, hz.1⟩, (H.compl_adj v z).mpr ⟨?_, hz.2.1⟩,
    (H.compl_adj w z).mpr ⟨?_, hz.2.2⟩⟩
  · rintro rfl; exact hz.2.1 uv.symm
  · rintro rfl; exact hz.1 uv
  · rintro rfl; exact hz.1 uw

theorem cycle_complement {n : ℕ} (hn : 6 ≤ n) : Common (cycleGraph n)ᶜ := by
  apply common_complement (cycleGraph n) 2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    exact fun _ => cycleGraph_degree_three_le.le
  simpa using hn

/-- These examples have no universal vertex. -/
theorem cycle_no_universal {n : ℕ} (hn : 6 ≤ n) (x : Fin n) :
    ∃ y, y ≠ x ∧ ¬ (cycleGraph n)ᶜ.Adj x y := by
  have d : (cycleGraph n).degree x = 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    exact cycleGraph_degree_three_le
  obtain ⟨y, e⟩ := ((cycleGraph n).degree_pos_iff_exists_adj x).mp (by omega)
  exact ⟨y, e.ne', fun h => ((cycleGraph n).compl_adj _ _ |>.mp h).2 e⟩


/-- Nonadjacency in a complete multipartite graph is transitive.
The first three consecutive vertices of the cycle violate this property. -/
theorem cycle_nonmultipartite {n : ℕ} (hn : 6 ≤ n) :
    ∃ x y z, ¬ (cycleGraph n)ᶜ.Adj x y ∧ ¬ (cycleGraph n)ᶜ.Adj y z ∧
      (cycleGraph n)ᶜ.Adj x z := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : (cycleGraph n).Adj a b := SimpleGraph.cycleGraph_adj'.mpr
    (Or.inr (by rw [Fin.sub_val_of_le (show a ≤ b from (by decide : (0 : ℕ) ≤ 1))]; rfl))
  have bc : (cycleGraph n).Adj b c := SimpleGraph.cycleGraph_adj'.mpr
    (Or.inr (by rw [Fin.sub_val_of_le (show b ≤ c from (by decide : (1 : ℕ) ≤ 2))]; rfl))
  refine ⟨a, b, c, fun e => ((cycleGraph n).compl_adj _ _ |>.mp e).2 ab,
    fun e => ((cycleGraph n).compl_adj _ _ |>.mp e).2 bc, ?_⟩
  rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj', Fin.sub_val_of_le
    (show a ≤ c from (by decide : 0 ≤ (2 : ℕ))), Fin.val_sub]
  change a ≠ c ∧ ¬ ((n - 2 + 0) % n = 1 ∨ 2 - 0 = 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    have e : 0 = (2 : ℕ) := congrArg Fin.val h
    omega
  omega

end
end StrongTarget
