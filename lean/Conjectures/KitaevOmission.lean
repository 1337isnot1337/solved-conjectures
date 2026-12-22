import Conjectures.KitaevEvenPartition

/-!
# Omitting an independent set

One seed tour may use an allowance e in the numerator of its budget.
The remaining balanced even tours preserve this allowance. For e = 0
three neighbors suffice, and for e = 1 two suffice.
-/

namespace KitaevTours.OpenList
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {A S : Finset V} {e : ℕ}

private theorem neighbors_first (graph : ∀ x y, x ≠ y → (F.c x y + F.c y x = 1 ↔ G.Adj x y))
    {w : V} (hw : w ∈ S) {xs : List V} (un : xs.Nodup)
    (out : ∀ x ∈ xs, x ∉ S) (bd : price G S F (xs ++ [w]) + 1 ≤ (xs.length+e)/2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ S) ∧
      ys.length = xs.length+S.card ∧ price G S F ys + 2 ≤ S.card + (xs.length+e)/2 := by
  have nw : w ∉ xs := fun h => out w h hw
  have un' : (xs ++ [w]).Nodup :=
    List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨nw,un⟩)
  have fresh (x) (hx : x ∈ S.erase w) : x ∉ xs ++ [w] := by
    obtain ⟨n,h⟩ := mem_erase.mp hx
    simp [n,show x ∉ xs from fun hz => out x hz h]
  have init : countIn S (xs ++ [w]) = 1 := by
    clear bd un un' nw fresh
    induction xs with
    | nil => simp [countIn,hw]
    | cons x xs ih =>
      rw [List.cons_append,countIn,ite_eq_right (out x List.mem_cons_self),zero_add]
      exact ih (fun y hy => out y (List.mem_cons_of_mem _ hy))
  obtain ⟨ys,hy,mem,len,num,small⟩ := fill_vertices (r:=(xs.length+e)/2) graph
    (erase_subset w S) fresh un' (by omega) (by omega)
  have := card_pos.mpr (show S.Nonempty from ⟨w,hw⟩)
  rw [card_erase_of_mem hw] at len num
  rw [List.length_append,List.length_singleton] at len
  refine ⟨ys,hy,?_,by omega,by omega⟩
  intro x
  rw [mem,mem_erase,List.mem_append,List.mem_singleton]
  by_cases eq : x = w
  · simp [eq,hw]
  simp [eq,or_comm]

variable [Fintype V]

theorem omit_even (H : Normalized G A D.costs F)
    (hs : 2 ≤ (neighbors G A).card) (wide : 3 ≤ (neighbors G A).card+e)
    (paid : (neighbors G A).card+e ≤ A.card) (T : Tour V)
    (un : T.nodes.Nodup) (size : 2 ≤ T.nodes.length)
    (sub : T.nodes.toFinset ⊆ univ \ (A ∪ neighbors G A))
    (cheap : T.price D.costs ≤ (T.nodes.length+e)/2)
    (rest : D.EvenCover ((univ \ (A ∪ neighbors G A)) \ T.nodes.toFinset)) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  let S := neighbors G A
  let L := univ \ (A ∪ S)
  let R := L \ T.nodes.toFinset
  have disj : Disjoint A S := separated H
  have part (x) (hx : x ∈ L) : x ∉ A ∧ x ∉ S := by
    have h := (mem_sdiff.mp hx).2
    exact ⟨fun ha => h (mem_union_left _ ha),fun hs' => h (mem_union_right _ hs')⟩
  have contained (x) (hx : x ∈ T.nodes) := part x (sub (List.mem_toFinset.mpr hx))
  obtain ⟨xs,w,p,hw,bd⟩ := cut G S F T (fun x hx => (contained x hx).2)
    (fun x hx => H.exit x (contained x hx).1) (Tour.price_pos F T size un)
  rw [H.tours T (fun x hx => (contained x hx).1)] at bd
  have cover (x) (hx : x ∈ xs) := contained x (p.mem_iff.mp hx)
  have len := p.length_eq
  obtain ⟨ys,uy,mem,ly,cost⟩ := neighbors_first (e:=e) H.graph hw (p.nodup_iff.mpr un)
    (fun x hx => (cover x hx).2) (by omega)
  have fresh (x) (hx : x ∈ R) : x ∉ ys := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact fun h => ((mem x).mp h).elim
      (fun h' => hn (List.mem_toFinset.mpr (p.mem_iff.mp h'))) (part x hx).2
  change 2 ≤ S.card at hs
  change 3 ≤ S.card+e at wide
  change S.card+e ≤ A.card at paid
  obtain ⟨zs,uz,all,lz,price'⟩ := fill_even (R:=R) (S:=S)
    (r:=S.card+(xs.length+e)/2-2) H rest (fun x hx => part x (mem_sdiff.mp hx).1)
    fresh uy (by omega) (by omega)
  have iff' (x) : x ∈ zs ↔ x ∉ A := by
    rw [all,mem]
    constructor
    · rintro ((hx|hx)|hx)
      · exact (cover x hx).1
      · exact disjoint_right.mp disj hx
      exact (part x (mem_sdiff.mp hx).1).1
    intro ha
    by_cases hx : x ∈ xs
    · exact .inl (.inl hx)
    by_cases h : x ∈ S
    · exact .inl (.inr h)
    exact .inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun he =>
      (mem_union.mp he).elim ha h⟩,fun he => hx (p.mem_iff.mpr (List.mem_toFinset.mp he))⟩)
  have total : zs.length = Fintype.card V - A.card := by
    have eq : zs.toFinset = univ \ A := by ext x; simp [iff']
    rw [← List.toFinset_card_of_nodup uz,eq,card_sdiff_of_subset (subset_univ _),card_univ]
  have le := card_le_univ A
  have ok : price G S F zs + 2 ≤ Fintype.card V / 2 := by omega
  cases zs with
  | nil => exact (List.not_mem_nil ((iff' w).mpr (disjoint_right.mp disj hw))).elim
  | cons x vs => exact word H x vs uz iff' ok

end
end KitaevTours.OpenList
