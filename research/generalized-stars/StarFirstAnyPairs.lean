import StarFirstAnyMate
import StarFirstAnyMixed

/-!
# The last charges at the middle split

Padding by disjoint safe pairs excludes even b. For odd b a cheap
arrow would improve one of the b pair costs, so every vertex is
eligible. Each safe b-set at the second threshold must then meet
every pair, which leaves b−1 final costs at that threshold.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n b A B : ℕ} {R : Finset (Fin r → Fin n)}

/-- The cost of one A-arrow and b−1 product arrows is too small. -/
private theorem no_discount (h : Hyp R b b A B) :
    n^b * A * (A*B)^(b-1) < R.card := by
  have low := h.low
  have size := h.size
  rcases le_total n (A*B*B) with small | large
  · apply lt_of_le_of_lt _ h.ld
    calc
      _ = n^(b-1) * A * (A*B)^(b-1) * n := by
        rw [show n^b = n^(b-1) * n by rw [← pow_succ, show b-1+1 = b by omega]]
        ac_rfl
      _ ≤ _ * (A*B*B) := Nat.mul_le_mul_left _ small
      _ = _ := by
        rw [show r-b-1 = b-1 by omega, show b+1 = b-1+2 by omega, pow_add]
        ring
  apply lt_of_le_of_lt _ h.la
  calc
    _ = n^b * A^2 * ((A*B)^(b-3) * (A*B*B)) := by
      rw [show b-1 = b-3+2 by omega, pow_add]
      ring
    _ ≤ n^b * A^2 * (n^(b-3) * n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h.small.le _) large)
    _ = _ := by
      rw [show r-2 = b+(b-3)+1 by omega, pow_succ n, pow_add n]
      ac_rfl

/-- Charging the other pairs by a transversal rules out each A-arrow. -/
private theorem all_eligible (h : Hyp R b b A B) (p : Mates R (A*B)) :
    ∀ x, Eligible R A x := by
  have low := h.low
  have size := h.size
  intro x y ne
  by_contra! price
  have eq := p.unique (x := x) (y := y)
    (mem_K.mpr ⟨ne, price.trans (Nat.le_mul_of_pos_right A h.bpos.le)⟩)
  obtain ⟨T, count, hx, hm, sep⟩ := p.transversal size x (show b-1 < b by omega)
  have upper := arrow_free_bound ne.symm price hx (show y ∉ T by rwa [eq]) (p.free sep)
  rw [count, show r-(b-1)-1 = b by omega] at upper
  exact (no_discount h).not_ge upper

/-- Every point outside the safe b-set has its mate in the set.
The two sides have equal sizes, so the converse holds as well. -/
private theorem hit_once (h : Hyp R b b A B) (f : Facts R b b A B) (p : Mates R (A*B)) :
    ∀ S : Finset (Fin r), S.card = b → safe R B S → ∀ x ∈ S, p.mate x ∉ S := by
  intro S size good
  have inside : Sᶜ.image p.mate ⊆ S := by
    intro y hy
    obtain ⟨x, out, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hz, hz'⟩ := f.hit x (all_eligible h p x) S size (mem_compl.mp out) good
    exact (p.unique hz') ▸ hz
  have equal : Sᶜ.image p.mate = S := by
    apply eq_of_subset_of_card_le inside
    rw [card_image_of_injective _ p.rev.injective, card_compl, Fintype.card_fin, size, h.size]
    omega
  intro x hx both
  rw [← equal] at both
  obtain ⟨z, hz, eq⟩ := mem_image.mp both
  exact mem_compl.mp hz ((p.rev.injective eq).symm ▸ hx)

/-- Any safe set of size below b can be padded to a forbidden
safe b-set if it is a nonempty subset of a transversal. -/
private theorem free_second (h : Hyp R b b A B) (f : Facts R b b A B)
    (p : Mates R (A*B)) (odd : Odd b)
    {T : Finset (Fin r)} (count : T.card = b-1) (sep : ∀ x ∈ T, p.mate x ∉ T) :
    Free R B T := by
  have pair (x : Fin r) : safe R B {x,p.mate x} := by
    intro y hy
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h.apos.le) (p.safe_pair h x y hy)
  intro S sub ne good
  have pos := h.low
  have lt : S.card < b := by have := card_le_card sub; omega
  obtain ⟨k, hk⟩ := odd
  by_cases even : S.card + 2*((b-S.card)/2) = b
  · have := (p.padding h.size pair (hit_once h f p) good even).1
    omega
  obtain ⟨x, hx⟩ := ne
  have out : p.mate x ∉ S := fun key => sep x (sub hx) (sub key)
  have more : safe R B (insert (p.mate x) S) := by
    have join := Stars.Nested.safe_union (pair x) good
    rwa [insert_union, singleton_union, insert_comm, insert_eq_of_mem hx] at join
  have card : (insert (p.mate x) S).card + 2*((b-S.card)/2) = b := by
    rw [card_insert_of_notMem out]
    omega
  exact (p.padding h.size pair (hit_once h f p) more card).2 x
    (mem_insert_of_mem hx) (mem_insert_self ..)

/-- At the middle split only odd b remains. One product cost and
the b−1 costs at the second threshold give the parity bound. -/
theorem middle_bound (h : Hyp R b b A B) (f : Facts R b b A B)
    (stop : ∀ x y z : Fin r, y ≠ x → z ≠ y → z ≠ x → y ∈ K R (A*B) x →
      z ∈ K R (A*B) y → False) :
    Odd b ∧ R.card ≤ n^b * (A*B) * B^(b-1) := by
  obtain ⟨p⟩ := mates_exist h f stop
  have low := h.low
  have size := h.size
  have odd : Odd b := by
    by_cases even : b%2 = 0
    · have empty : safe R (A*B) ∅ := by simp [safe]
      have count : (∅ : Finset (Fin r)).card + 2*(b/2) = b := by rw [card_empty]; omega
      have := (p.padding size (p.safe_pair h) (fun S eq hs => (f.miss S eq hs).elim)
        empty count).1
      omega
    exact ⟨b/2, by omega⟩
  let x : Fin r := ⟨0, by omega⟩
  obtain ⟨T, count, hx, hm, sep⟩ := p.transversal size x (show b-1 < b by omega)
  have cap := arrow_free_bound (p.diff x).symm (mem_K.mp (p.arrow x)).2 hx hm
    (free_second h f p odd count sep)
  rw [count, show r-(b-1)-1 = b by omega] at cap
  exact ⟨odd,cap⟩

end Stars.FirstAny
