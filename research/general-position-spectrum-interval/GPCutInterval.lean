import GPCutParts
import GPFour

/-! # A split into traceable parts in a graph with a cut vertex -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full interval for a split between traceable induced parts
when deleting z disconnects the graph. The crossing edges form a
complete bipartite graph on the nonempty contact sets Z and C. -/
theorem cut_split_interval (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B Z C : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (za : Z ⊆ A) (cb : C ⊆ B)
    (cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ x ∈ Z ∧ y ∈ C)
    (path : HasPath U A) (other : HasPath U B) (left : Z.Nonempty) (right : C.Nonempty)
    (z : V) (cut : DisconnectedOn U (univ.erase z)) : Interval U := by
  intro D E o e t lo hi
  by_cases large : 4 ≤ t
  · obtain ⟨S,g,size⟩ := score_max E
    exact split_parts_band U sym loopless A B Z C cover dis za cb cross
      path other left right t large
      (hi.trans (size.symm.trans_le (cap_upper U E e univ S (subset_univ _) g)))
  rcases lo.eq_or_lt with eq | lt
  · exact ⟨D,o,eq⟩
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have ab := (cross _ (za ha) _ (cb hb)).mpr ⟨ha,hb⟩
  have ne : a ≠ b := fun h => loopless _ (h ▸ ab)
  have size : ({a,b} : Finset V).card = 2 := by simp [ne]
  have low : 2 ≤ score D := by
    rw [← size]
    apply score_bound
    intro x hx y hy v hv xy yv xv
    have := two_lt_card_iff.mpr ⟨x,y,v,hx,hy,hv,xy,xv,yv⟩
    omega
  have conn : ¬ DisconnectedOn U univ := by
    intro h
    rw [← cover] at h
    exact (split_paths path other h).2.2 a (za ha) b (cb hb) ab
  rw [show t = 3 by omega]
  exact cut_parts_three sym loopless conn cut cover dis path other o (by omega)

end GPInterval.Rank
