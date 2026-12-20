import Conjectures.KitaevTours
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

namespace KitaevTours
noncomputable section
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- An acyclic orientation. Whenever the ends of a directed path are
adjacent, every pair of distinct vertices along that path is adjacent. -/
structure SemiTransitive (G : SimpleGraph V) where
  arc : V → V → Prop
  adj : ∀ {x y}, G.Adj x y ↔ arc x y ∨ arc y x
  antisymm : ∀ {x y}, Relation.ReflTransGen arc x y → Relation.ReflTransGen arc y x → x = y
  clique : ∀ {x u v y}, G.Adj x y → Relation.ReflTransGen arc x u →
    Relation.ReflTransGen arc u v → Relation.ReflTransGen arc v y → u ≠ v → G.Adj u v

/-- Count the edges on a route, including the last step to the endpoint. -/
def edgeSteps (G : SimpleGraph V) (u z : V) : List V → ℕ
  | [] => if G.Adj u z then 1 else 0
  | v :: vs => (if G.Adj u v then 1 else 0) + edgeSteps G v z vs

private theorem cost_snoc (D : Costs V) (u v z : V) (vs : List V) :
    D.cost u z (vs ++ [v]) = D.cost u v vs + D.c z v := by
  induction vs generalizing u with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,Costs.cost,ih,add_assoc]

namespace SemiTransitive
variable (D : SemiTransitive G)

abbrev Reach := Relation.ReflTransGen D.arc

/-- The entry in row x and column y is the cost of going from y to x. -/
def entry (x y : V) : ℕ :=
  if D.Reach y x then 0 else if D.Reach x y ∧ ¬ G.Adj x y then 2 else 1

private theorem entry_pos {x y : V} (h : ¬D.Reach y x) : 1 ≤ D.entry x y := by
  rw [entry,ite_eq_right h]
  split <;> decide

theorem triangle (x y z : V) : D.entry x z ≤ D.entry x y + D.entry y z := by
  by_cases hzx : D.Reach z x
  · rw [entry,ite_eq_left hzx]
    exact Nat.zero_le _
  rw [entry,ite_eq_right hzx]
  split
  · next h =>
      have hne : x ≠ z := by rintro rfl; exact hzx .refl
      by_cases hyx : D.Reach y x
      · have hzy : ¬D.Reach z y := fun hz => hzx (hz.trans hyx)
        have hny : ¬G.Adj y z := fun e => h.2 (D.clique e hyx h.1 .refl hne)
        have he : D.entry y z = 2 := by simp [entry,hzy,hyx.trans h.1,hny]
        omega
      by_cases hzy : D.Reach z y
      · have hny : ¬G.Adj x y := fun e => h.2 (D.clique e .refl h.1 hzy hne)
        have he : D.entry x y = 2 := by simp [entry,hyx,h.1.trans hzy,hny]
        omega
      exact Nat.add_le_add (D.entry_pos hyx) (D.entry_pos hzy)
  by_cases hyx : D.Reach y x
  · have hzy : ¬D.Reach z y := fun hz => hzx (hz.trans hyx)
    exact (D.entry_pos hzy).trans (Nat.le_add_left _ _)
  exact (D.entry_pos hyx).trans (Nat.le_add_right _ _)

theorem pair_sum (x y : V) (hne : x ≠ y) :
    D.entry x y + D.entry y x = if G.Adj x y then 1 else 2 := by
  have hs : G.Adj y x ↔ G.Adj x y := ⟨fun h => h.symm,fun h => h.symm⟩
  by_cases hxy : D.Reach x y
  · have hyx : ¬D.Reach y x := fun h => hne (D.antisymm hxy h)
    by_cases he : G.Adj x y <;> simp [entry,hxy,hyx,he]
  by_cases hyx : D.Reach y x
  · by_cases he : G.Adj x y <;> simp [entry,hxy,hyx,hs,he]
  have he : ¬G.Adj x y := fun h => (D.adj.mp h).elim
    (fun e => hxy (.single e)) (fun e => hyx (.single e))
  simp [entry,hxy,hyx,he]

def costs : Costs V where
  c := D.entry
  diag x := ite_eq_left (show D.Reach x x from .refl)
  tri := D.triangle
  pair x y h := by rw [D.pair_sum x y h]; split <;> simp

theorem pair_iff (x y : V) (hne : x ≠ y) :
    D.costs.c x y + D.costs.c y x = 1 ↔ G.Adj x y := by
  change D.entry x y + D.entry y x = 1 ↔ _
  rw [D.pair_sum x y hne]
  split <;> simp_all

private theorem step_bound (x y : V) :
    D.costs.c y x + D.costs.c x y + (if G.Adj x y then 1 else 0) ≤ 2 := by
  by_cases h : x = y
  · subst y
    simp [D.costs.diag]
  rw [add_comm (D.costs.c y x)]
  change D.entry x y + D.entry y x + _ ≤ _
  rw [D.pair_sum x y h]
  split <;> decide

/-- The two directions together pay one per edge and at most two per
other step, even on a route with repeated vertices. -/
theorem reverse_bound (u z : V) (vs : List V) :
    D.costs.cost u z vs + D.costs.cost z u vs.reverse + edgeSteps G u z vs ≤
      2 * (vs.length+1) := by
  induction vs generalizing u with
  | nil => simpa only [Costs.cost,List.reverse_nil,edgeSteps,List.length_nil] using D.step_bound u z
  | cons v vs ih =>
    rw [List.reverse_cons,cost_snoc,Costs.cost,edgeSteps,List.length_cons]
    have := D.step_bound u v
    have := ih v
    omega

private theorem edgeSteps_chain {u z : V} {vs : List V}
    (h : List.IsChain G.Adj (u :: (vs ++ [z]))) :
    edgeSteps G u z vs = vs.length+1 := by
  induction vs generalizing u with
  | nil =>
    have he : G.Adj u z := (List.isChain_cons_cons.mp h).1
    simp [edgeSteps,he]
  | cons v vs ih =>
    obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp h
    rw [edgeSteps,ite_eq_left he,ih ht,List.length_cons,add_comm 1]

variable [DecidableEq V] [Fintype V] [Nontrivial V]
include D

/-- A tour of length n containing b graph edges gives a representing
word with a positive number k of copies satisfying 2k + b ≤ 2n. -/
theorem word_bound (u : V) (vs : List V) (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ 2*k + edgeSteps G u u vs ≤ 2 * (vs.length+1) ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have h := D.reverse_bound u u vs
  obtain ⟨xs,hcover,hcost⟩ : ∃ xs : List V, (∀ v, v ∈ u :: xs) ∧
      2 * D.costs.cost u u xs + edgeSteps G u u vs ≤ 2 * (vs.length+1) := by
    by_cases hle : D.costs.cost u u vs ≤ D.costs.cost u u vs.reverse
    · exact ⟨vs,cover,by omega⟩
    exact ⟨vs.reverse,fun v => by simpa using cover v,by omega⟩
  obtain ⟨w,hw,ha⟩ := D.costs.tour_word u xs hcover
  refine ⟨_,w,D.costs.cost_pos u xs hcover,hcost,hw,fun x y hne => ?_⟩
  rw [← alternates_iff hne,ha x y hne,D.pair_iff x y hne]

/-- A cyclic ordering with b adjacent steps saves at least ⌈b/2⌉ copies. -/
theorem cyclic_bound (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ k + (edgeSteps G u u vs + 1)/2 ≤ Fintype.card V ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have hall : (u :: vs).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (cover v)
  have hn := List.toFinset_card_of_nodup unique
  rw [hall,Finset.card_univ,List.length_cons] at hn
  obtain ⟨k,w,hp,hk,hw⟩ := D.word_bound u vs cover
  exact ⟨k,w,hp,by omega,hw⟩

/-- A Hamilton cycle gives the half-order bound. -/
theorem hamiltonian_bound (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) (cycle : List.IsChain G.Adj (u :: (vs ++ [u]))) :
    ∃ (k : ℕ) (w : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, w.count x = k) ∧ ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y) := by
  have hall : (u :: vs).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (cover v)
  have hn := List.toFinset_card_of_nodup unique
  rw [hall,Finset.card_univ,List.length_cons] at hn
  obtain ⟨k,w,hp,hk,hw⟩ := D.cyclic_bound u vs unique cover
  rw [edgeSteps_chain cycle] at hk
  exact ⟨k,w,hp,by omega,hw⟩

end SemiTransitive
end
end KitaevTours
