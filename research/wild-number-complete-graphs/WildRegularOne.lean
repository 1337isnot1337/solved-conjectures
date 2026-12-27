import WildRegularZero

/-!
# At least two images remain in a four-cycle

Suppose there is just one source x with internal image. For one of
the two relative permutations, x maps to its opposite. Its square
must then pair the other two points of the block, contradicting
disjointness of the squares.
-/

namespace WildFour.Factorization
open Finset

variable {X : Type*} [DecidableEq X] {P Q R : Equiv.Perm X} {U : Finset X}

omit [DecidableEq X] in
private theorem deranged (hp : Fours P) (x : X) : P x ≠ x :=
  fun h => hp.2 x ((congrArg P h).trans h)

private theorem orbit_card (hp : Fours P) (x : X) :
    ({x, P x, P (P x), P (P (P x))} : Finset X).card = 4 := by
  have last : P (P (P x)) ≠ x := fun h => deranged hp x ((congrArg P h.symm).trans (hp.1 x))
  rw [card_insert_of_notMem (by simp [(deranged hp x).symm, (hp.2 x).symm, last.symm]),
    card_insert_of_notMem (by simp [(deranged hp (P x)).symm, (hp.2 (P x)).symm]),
    card_pair (deranged hp (P (P x))).symm]

theorem regular_block (hp : Fours P) (x : X) :
    ∃ U : Finset X, U.card = 4 ∧ ∀ y, P y ∈ U ↔ y ∈ U := by
  refine ⟨_, orbit_card hp x, ?_⟩
  intro y
  have prev : P y = x ↔ y = P (P (P x)) := by
    conv_lhs => rhs; rw [← hp.1 x]
    exact P.injective.eq_iff
  simp only [mem_insert, mem_singleton, prev, P.injective.eq_iff]
  tauto

private theorem orbit_mem (hp : Fours P) (four : U.card = 4)
    (closed : ∀ x, P x ∈ U ↔ x ∈ U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    y = x ∨ y = P x ∨ y = P (P x) ∨ y = P (P (P x)) := by
  have step (z : X) := (closed z).mpr
  have eq : ({x, P x, P (P x), P (P (P x))} : Finset X) = U := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hx (insert_subset (step _ hx) (insert_subset (step _ (step _ hx))
        (singleton_subset_iff.mpr (step _ (step _ (step _ hx))))))
    rw [four, orbit_card hp]
  rwa [← eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hy

variable [Fintype X]

/-- If x maps to its opposite and is the only internal source,
then both remaining points must be paired by the square. -/
private theorem opposite (size : Fintype.card X = 8) (hp : Fours P) (hq : Fours Q)
    (pq : Apart P Q) (four : U.card = 4) (closed : ∀ x, P x ∈ U ↔ x ∈ U)
    {x : X} (hx : x ∈ U) (opp : Q x = P (P x))
    (only : ∀ z ∈ U, Q z ∈ U → z = x) : False := by
  have p := (closed x).mpr hx
  have q : Q x ∈ U := by rw [opp]; exact (closed _).mpr p
  have qp : Q (P x) ∉ U := fun h => deranged hp x (only _ p h)
  have qq : Q (Q x) ∉ U := fun h => deranged hq x (only _ q h)
  have qqq : Q (Q (Q x)) ∉ U := by
    intro h
    have same := only _ h (show Q (Q (Q (Q x))) ∈ U by rw [hq.1]; exact hx)
    exact deranged hq x ((congrArg Q same.symm).trans (hq.1 x))
  have qqp : Q (Q (P x)) ∉ U := by
    intro h
    rcases orbit_mem hp four closed hx h with h | h | h | h
    · exact qq (by rw [← h, hq.1]; exact p)
    · exact hq.2 _ h
    · exact qp (by rw [Q.injective (h.trans opp.symm)]; exact hx)
    exact pq (P x) h.symm
  -- The three sources in U other than x and the two distinct
  -- exterior sources Q²x and Q(Px) would all have exterior images.
  have neq : Q (P x) ≠ Q (Q x) := fun h =>
    deranged hp (P x) (opp.symm.trans (Q.injective h).symm)
  let S := insert (Q (P x)) (insert (Q (Q x)) (U.erase x))
  have bound : S.card ≤ Uᶜ.card := by
    refine card_le_card_of_injOn Q ?_ Q.injective.injOn
    intro z hz
    refine mem_compl.mpr ?_
    rcases mem_insert.mp hz with rfl | hz
    · exact qqp
    rcases mem_insert.mp hz with rfl | hz
    · exact qqq
    exact fun h => (mem_erase.mp hz).1 (only _ (mem_erase.mp hz).2 h)
  unfold S at bound
  rw [card_insert_of_notMem (by simp [neq, qp]), card_insert_of_notMem (by simp [qq]),
    card_erase_of_mem hx, card_compl, size, four] at bound
  omega

theorem regular_two (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (hr : Fours R)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R) (rel : ∀ x, P (R x) = Q x)
    (four : U.card = 4) (closed : ∀ x, P x ∈ U ↔ x ∈ U) :
    2 ≤ (U.filter fun x => Q x ∈ U).card := by
  by_contra small
  have existsQ : ∃ x ∈ U, Q x ∈ U := by
    by_contra none
    exact regular_zero size hp hq hr pq pr qr rel four closed fun x hx h => none ⟨x, hx, h⟩
  obtain ⟨x, hx, q⟩ := existsQ
  have only (z) (hz : z ∈ U) (h : Q z ∈ U) : z = x :=
    card_le_one.mp (show (U.filter fun t => Q t ∈ U).card ≤ 1 by omega)
      z (mem_filter.mpr ⟨hz, h⟩) x (mem_filter.mpr ⟨hx, q⟩)
  rcases orbit_mem hp four closed hx q with h | h | h | h
  · exact deranged hq x h
  · exact deranged hr x (P.injective ((rel x).trans h))
  · exact opposite size hp hq pq four closed hx h only
  exact opposite size hp hr pr four closed hx (P.injective ((rel x).trans h))
    fun z hz h => only z hz (by rw [← rel z]; exact (closed _).mpr h)

end WildFour.Factorization
