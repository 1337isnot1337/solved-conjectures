import Conjectures.ZanelloLevelInterval.Positive

/-!
# Zanello's Interval Conjecture for level algebras

Zanello's Interval Conjecture 1.1(i) says that if two Hilbert functions of standard graded Artinian
level algebras differ in one degree only, then every integer between the two values in that degree
also occurs, with the other values unchanged. The property `IntervalProperty K e` is this statement
over the field `K` in socle degree `e`. The definitions are in `ZanelloLevelInterval.Defs`.

* `level_15_16_12_2`, `level_15_18_12_2` and `not_level_15_17_12_2`: over every field
  `(1, 15, 16, 12, 2)` and `(1, 15, 18, 12, 2)` are level Hilbert functions and
  `(1, 15, 17, 12, 2)` is not.
* `quartic_type_two` and `quartic_gap_iff`: the family of type two, and the family of quartic
  vectors whose middle entry takes exactly three values, over every field.
* `exists_long_gap` and `not_intervalProperty`: gaps of every length in every socle degree at least
  four, over every field. `quintic_example` is a displayed example in
  socle degree five.
* `isLevelHilbert_one_iff` and `isLevelHilbert_two_iff`: the level Hilbert functions of socle
  degrees one and two, over every field.
* `intervalProperty_three`: the property in socle degree three over infinite fields with `2 ≠ 0`.
* `intervalProperty_iff`: in characteristic zero the property holds in socle degree `e` exactly
  when `e ≤ 3`.

Level algebras are studied through their inverse systems. The equivalence is
`isLevelHilbert_iff`. No published theorem is assumed.
-/

namespace ZanelloLevelInterval

/-- **Disproof of Zanello's Interval Conjecture 1.1(i)** over every field. -/
theorem interval_conjecture_false (K : Type*) [Field K] : ¬ ∀ e, IntervalProperty K e :=
  fun h => not_intervalProperty K le_rfl (h 4)

/-- The Interval Conjecture 1.1(i) in the wording of the source, for finite vectors: if `v` and `v`
with its entry in position `i` raised by `α > 0` are level, then raising that entry by any
`β ≤ α` gives a level vector. It fails over every field. -/
theorem interval_conjecture_vector_false (K : Type*) [Field K] :
    ¬ ∀ (v : List ℕ) (i α : ℕ), 0 < α → i < v.length → IsLevelVector K v →
      IsLevelVector K (v.set i (v.getD i 0 + α)) →
        ∀ β ≤ α, IsLevelVector K (v.set i (v.getD i 0 + β)) :=
  fun h => not_level_15_17_12_2 K
    (h [1, 15, 16, 12, 2] 2 2 (by omega) (by simp) (level_15_16_12_2 K) (level_15_18_12_2 K) 1
      (by omega))

/-- Small checks of the definition: `(1, 2, 3)` is level and `(1, 2, 4)` is not. -/
theorem level_1_2_3 (K : Type*) [Field K] :
    IsLevelVector K [1, 2, 3] ∧ ¬ IsLevelVector K [1, 2, 4] := by
  have h2 : Nat.multichoose 2 2 = 3 := by rw [Nat.multichoose_eq]; rfl
  constructor
  · refine (isLevelHilbert_two_iff (K := K)).2 ⟨rfl, by simp, by simp [h2], fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 3 ≤ j by omega)]
    rfl
  · intro h
    have := ((isLevelHilbert_two_iff (K := K)).1 h).2.2.1
    simp [h2] at this

end ZanelloLevelInterval
