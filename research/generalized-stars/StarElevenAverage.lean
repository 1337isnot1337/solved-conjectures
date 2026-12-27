import StarElevenBase

/-!
# Averaging the four-clique degrees

A single group saves eight incidences under the pointwise bound of
eight. Without a group, a pointwise bound of seven suffices apart from
the case of seventeen cliques on ten vertices.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V L R : Finset A}

private theorem incidences (s : Setup E H V) :
    (∑ x ∈ V, linkDegree E {x}) = E.card * 4 := by
  simp only [linkDegree, singleton_subset_iff, card_filter]
  rw [sum_comm]
  refine sum_const_nat fun F hf => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (s.inside F hf), s.uniform F hf]

/-- Four points of degree at most six save two incidences apiece.
Only the remainders three and four in the first block need a closer count. -/
theorem average_group (s : Setup E H V) (g : Group H V L R)
    (cap : ∀ x ∈ V, linkDegree E {x} ≤ 8)
    (low : ∀ x ∈ rim L R, linkDegree E {x} ≤ 6)
    (excess : rounded V.card 6 4 < E.card) : V.card = 9 ∨ V.card = 10 := by
  have sub := union_subset g.left g.right
  have size : (L ∪ R).card = 7 := by
    have h := card_union_add_card_inter L R
    rw [g.three, g.fiveL, g.fiveR] at h
    omega
  have seven := card_le_card sub
  rw [size] at seven
  have four : (rim L R).card = 4 := by
    rw [rim, card_sdiff_of_subset (inter_subset_left.trans subset_union_left), size, g.three]
  have row (x : A) (hx : x ∈ V) :
      linkDegree E {x} + (if x ∈ rim L R then 2 else 0) ≤ 8 := by
    split
    · exact Nat.add_le_add_right (low x ‹_›) 2
    exact cap x hx
  have inc := sum_le_sum row
  have rimSub : rim L R ⊆ V := sdiff_subset.trans sub
  rw [sum_add_distrib, incidences s, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr rimSub, sum_const_nat (m := 2) (fun _ _ => rfl), four,
    sum_const_nat (m := 8) (fun _ _ => rfl)] at inc
  have residues : ∀ b : Fin 6, 8 * b.val ≤ 23 + 4 * b.val.choose 4 ∨
      b.val = 3 ∨ b.val = 4 := by decide
  have slack := residues ⟨V.card % 6, Nat.mod_lt _ (by decide)⟩
  dsimp only at slack
  unfold rounded at excess
  rw [show Nat.choose 6 4 = 15 by decide] at excess
  omega

/-- With all degrees at most seven only one excess is possible. -/
theorem average_light (s : Setup E H V) (size : 6 ≤ V.card)
    (cap : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (excess : rounded V.card 6 4 < E.card) : V.card = 10 ∧ E.card = 17 := by
  have inc := sum_le_sum cap
  rw [incidences s, sum_const_nat (m := 7) (fun _ _ => rfl)] at inc
  have residues : ∀ b : Fin 6, 7 * b.val ≤ 21 + 4 * b.val.choose 4 ∨
      b.val = 4 ∧ b.val.choose 4 = 1 := by decide
  have slack := residues ⟨V.card % 6, Nat.mod_lt _ (by decide)⟩
  dsimp only at slack
  unfold rounded at excess
  rw [show Nat.choose 6 4 = 15 by decide] at excess
  omega

end Stars.Eleven
