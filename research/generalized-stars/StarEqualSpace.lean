import StarEqualLight

/-! # Overlap of two seven-point neighbourhoods

Two high points sharing no member account for fourteen of the sixteen
members. A point outside their closed neighbourhoods therefore has
degree at most two, spending five of the six available units of deficit.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {x z : A}

private theorem separate {y : A} (ne : x ≠ y) (apart : y ∉ nbr E x) :
    Disjoint (E.filter ({x} ⊆ ·)) (E.filter ({y} ⊆ ·)) := by
  refine disjoint_left.mpr fun T a b => ?_
  rw [mem_filter, singleton_subset_iff] at a b
  exact apart (mem_nbr.mpr ⟨ne.symm, T, a.1, a.2, b.2⟩)

/-- The common part has size four or five. -/
theorem space (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ y ∈ V, linkDegree E {y} ≤ 7) (hx : x ∈ V) (hz : z ∈ V)
    (ne : x ≠ z) (apart : z ∉ nbr E x)
    (dx : linkDegree E {x} = 7) (dz : linkDegree E {z} = 7)
    (nx : (nbr E x).card = 6) (nz : (nbr E z).card = 6) :
    4 ≤ (nbr E x ∩ nbr E z).card ∧ (nbr E x ∩ nbr E z).card ≤ 5 := by
  let U := insert x (insert z (nbr E x ∪ nbr E z))
  have sub : U ⊆ V := insert_subset hx (insert_subset hz
    (union_subset (s.nbr_subset x) (s.nbr_subset z)))
  have xa : x ∉ nbr E z := by
    intro h
    obtain ⟨_, T, ht, zt, xt⟩ := mem_nbr.mp h
    exact apart (mem_nbr.mpr ⟨ne.symm, T, ht, xt, zt⟩)
  have sz : U.card + (nbr E x ∩ nbr E z).card = 14 := by
    have x0 : x ∉ nbr E x := fun h => (mem_nbr.mp h).1 rfl
    have z0 : z ∉ nbr E z := fun h => (mem_nbr.mp h).1 rfl
    unfold U
    rw [card_insert_of_notMem (by simp [ne, x0, xa]), card_insert_of_notMem
      (by simp [apart, z0])]
    have := card_union_add_card_inter (nbr E x) (nbr E z)
    omega
  have small (y) (hy : y ∈ V \ U) : linkDegree E {y} ≤ 2 := by
    have out := (mem_sdiff.mp hy).2
    simp only [U, mem_insert, mem_union, not_or] at out
    have sep := disjoint_union_left.mpr
      ⟨separate (Ne.symm out.1) out.2.2.1, separate (Ne.symm out.2.1) out.2.2.2⟩
    have bound := card_le_card (union_subset
      (union_subset (filter_subset ({x} ⊆ ·) E) (filter_subset ({z} ⊆ ·) E))
      (filter_subset ({y} ⊆ ·) E))
    rw [card_union_of_disjoint sep, card_union_of_disjoint (separate ne apart)] at bound
    unfold linkDegree at *
    omega
  have inside := sum_le_sum fun y hy => light y (sub hy)
  have outside := sum_le_sum small
  have total := sum_sdiff sub (f := fun y => linkDegree E {y})
  rw [degree_sum s.uniform s.inside] at total
  rw [sum_const, smul_eq_mul] at inside outside
  rw [card_sdiff_of_subset sub] at outside
  have := card_le_card sub
  omega

end Stars.Eleven.Light
