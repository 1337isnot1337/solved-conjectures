import WildRegularDefs

/-!
# The relative permutation cannot interchange the blocks

Each square preserves both blocks. On four points the images of a point
under three disjoint perfect matchings exhaust the other three points.
This forces the product of the first two squares to equal the third.
-/

namespace WildFour.Factorization
open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {P Q R : Equiv.Perm X} {U : Finset X}

private theorem swap_blocks (size : Fintype.card X = 8) (four : U.card = 4)
    (zero : ∀ x ∈ U, Q x ∉ U) (x : X) : Q x ∈ U ↔ x ∉ U := by
  have eq : U.image Q = Uᶜ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr (zero z hz)
    rw [card_compl, size, card_image_of_injective _ Q.injective, four]
  refine ⟨fun h hx => zero x hx h, fun hx => ?_⟩
  by_contra h
  obtain ⟨z, hz, same⟩ := mem_image.mp (show Q x ∈ U.image Q by rw [eq]; exact mem_compl.mpr h)
  exact hx (Q.injective same ▸ hz)

/-- If the second permutation sends every point out of a block,
the three squares would have to share an edge. -/
theorem regular_zero (size : Fintype.card X = 8)
    (hp : Fours P) (hq : Fours Q) (hr : Fours R)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R) (rel : ∀ x, P (R x) = Q x)
    (four : U.card = 4) (closed : ∀ x, P x ∈ U ↔ x ∈ U)
    (zero : ∀ x ∈ U, Q x ∉ U) : False := by
  have q := swap_blocks size four zero
  have r (x : X) : R x ∈ U ↔ x ∉ U := by rw [← closed (R x), rel, q]
  have p2 (x : X) : P (P x) ∈ U ↔ x ∈ U := (closed _).trans (closed x)
  have q2 (x : X) : Q (Q x) ∈ U ↔ x ∈ U := by rw [q, q, not_not]
  have r2 (x : X) : R (R x) ∈ U ↔ x ∈ U := by rw [r, r, not_not]
  have fill (x y : X) (same : y ∈ U ↔ x ∈ U) :
      y = x ∨ y = P (P x) ∨ y = Q (Q x) ∨ y = R (R x) := by
    let B := if x ∈ U then U else Uᶜ
    have mem (z : X) (h : z ∈ U ↔ x ∈ U) : z ∈ B := by
      unfold B
      split
      · exact h.mpr (by assumption)
      exact mem_compl.mpr (mt h.mp (by assumption))
    have card : B.card = 4 := by
      unfold B
      split
      · exact four
      rw [card_compl, size, four]
    have eq : ({x, P (P x), Q (Q x), R (R x)} : Finset X) = B := by
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem _ Iff.rfl) (insert_subset (mem _ (p2 x))
          (insert_subset (mem _ (q2 x)) (singleton_subset_iff.mpr (mem _ (r2 x)))))
      rw [card, card_insert_of_notMem (by simp [(hp.2 x).symm, (hq.2 x).symm, (hr.2 x).symm]),
        card_insert_of_notMem (by simp [pq x, pr x]), card_pair (qr x)]
    have hy := mem y same
    rwa [← eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hy
  have product (x : X) : P (P (Q (Q x))) = R (R x) := by
    rcases fill x _ ((p2 _).trans (q2 x)) with h | h | h | h
    · exact (pq x ((congrArg (fun z => P (P z)) h.symm).trans (hp.1 _))).elim
    · exact (hq.2 x (P.injective (P.injective h))).elim
    · exact (hp.2 _ h).elim
    exact h
  have commute (x : X) : P (Q x) = Q (P x) := by
    obtain ⟨y, rfl⟩ := R.surjective x
    rw [← rel (R y), ← product, hp.1, rel]
  have commute2 (x : X) : P (Q (Q x)) = Q (Q (P x)) := by rw [commute, commute]
  obtain ⟨x, _⟩ := card_pos.mp (show 0 < U.card by omega)
  rcases fill x _ (closed x) with h | h | h | h
  · exact hp.2 x ((congrArg P h).trans h)
  · have e := (P.injective h).symm
    exact hp.2 x ((congrArg P e).trans e)
  · exact hp.2 x ((congrArg P h).trans ((commute2 x).trans
      ((congrArg (fun z => Q (Q z)) h).trans (hq.1 x))))
  have eq := (P.injective (h.trans (product x).symm)).trans (commute2 x)
  exact qr x (((congrArg (fun z => Q (Q z)) eq).trans (hq.1 _)).trans h)

end WildFour.Factorization
