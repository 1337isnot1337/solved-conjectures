import Conjectures.UlamOddHighChain

/-! Each missing basis position leaves space for one more strict rank increase. Consequently every small subset of a basis is closed up to the first missing size. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P} {S T I J : Finset P} {x y : P}

theorem flat_inter : flat cl S I ∩ flat cl S J ⊆ flat cl S (I ∩ J) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_inter.mp hx
  refine mem_flat.mpr fun y hy miss => ?_
  by_cases ok : y ∈ I
  · exact mem_flat.mp b _ hy fun h => miss (mem_inter.mpr ⟨ok,h⟩)
  exact mem_flat.mp a _ hy ok

theorem Basis.in_flat (h : Basis d X cl S) (i : I ⊆ S) : I ⊆ flat cl S I :=
  fun _ hx => (h.at_position (i hx)).mpr hx

theorem Basis.flat_size (h : Basis d X cl S) (i : I ⊂ S) : (flat cl S I).card ∈ X := by
  obtain ⟨x,hx,miss⟩ := not_subset.mp i.2
  refine h.closed _ (h.fixed_flat _) ?_
  exact fun e => miss ((h.at_position hx).mp (show x ∈ flat cl S I from e.symm ▸ mem_univ x))

theorem Basis.flat_rank (h : Basis d X cl S) {I : Finset P} (i : I ⊆ S) :
    rk X (flat cl S I) ≤ I.card := by
  by_cases all : S ⊆ I
  · rw [Subset.antisymm i all,h.card]
    exact h.rank_le _
  obtain ⟨x,hx,miss⟩ := not_subset.mp all
  have j : insert x I ⊆ S := insert_subset hx i
  have sub : flat cl S I ⊂ flat cl S (insert x I) := by
    refine ⟨?_,fun a => miss ((h.at_position hx).mp (a (h.in_flat j (mem_insert_self _ _))))⟩
    exact fun _ m => mem_flat.mpr fun y hy n => mem_flat.mp m y hy
      (fun b => n (mem_insert_of_mem b))
  have lt := h.rank_lt (h.fixed_flat _) (card_lt_card sub)
  have next := h.flat_rank j
  rw [card_insert_of_notMem miss] at next
  omega
termination_by d-I.card
decreasing_by
  have f := card_le_card j
  rw [card_insert_of_notMem miss,h.card] at f
  rw [card_insert_of_notMem miss]
  omega

theorem Basis.flat_eq (h : Basis d X cl S) (i : I ⊆ S) (all : range (I.card+1) ⊆ X) :
    flat cl S I = I := by
  refine (eq_of_subset_of_card_le (h.in_flat i) ?_).symm
  by_contra! more
  have sub : range (I.card+1) ⊆ X.filter (· < (flat cl S I).card) := by
    intro j hj
    exact mem_filter.mpr ⟨all hj,lt_of_lt_of_le (mem_range.mp hj) more⟩
  have lim := (card_le_card sub).trans (h.flat_rank i)
  rw [card_range] at lim
  omega

end
end Ulam.Odd.High
