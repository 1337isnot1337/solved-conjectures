import GPHamiltonianCut

/-! # Moving a degree-two vertex into the interior of a spanning path -/

namespace GPInterval.Rank.Pair
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ}

/-- Traversing the prefix ending at p in reverse starts at p. -/
theorem straight_path (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r) (p : V) :
    ∃ s, PathOrder U (front r (r p + 1)) s ∧ s p = 0 := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  refine ⟨_, middle_order (reverse_order sym ord) _ (reverseRank r p) (Fintype.card V)
    (by unfold reverseRank; omega) le_rfl ?_, Nat.sub_self _⟩
  intro u
  rw [mem_front]
  have := lt u
  have := lt p
  unfold reverseRank
  omega

/-- Reverse the segment strictly before q. The only new step is from the
original starting vertex x to q, using the supplied edge. -/
private theorem turn_prefix (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r)
    {x q : V} (first : r x = 0) (edge : U x q) :
    PathOrder U univ (fun u => if r u < r q then r q - 1 - r u else r u) := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  have := lt q
  constructor
  · intro u _
    rw [card_univ]
    have := lt u
    split <;> omega
  · intro j hj
    rw [card_univ] at hj
    by_cases left : j < r q
    · obtain ⟨u, hu, eq⟩ := ord.onto (r q - 1 - j) (by rw [card_univ]; omega)
      exact ⟨u, hu, by split <;> omega⟩
    obtain ⟨u, hu, eq⟩ := ord.onto j (by rwa [card_univ])
    exact ⟨u, hu, by split <;> omega⟩
  · intro u hu v hv eq
    apply ord.inj u hu v hv
    split_ifs at eq <;> omega
  intro u hu v hv step
  by_cases forward : r u + 1 = r v
  · exact ord.next u hu v hv forward
  by_cases backward : r v + 1 = r u
  · exact (sym u v).mpr (ord.next v hv u hu backward)
  have ux := ord.inj u hu x (mem_univ _) (by split_ifs at step <;> omega)
  have vq := ord.inj v hv q (mem_univ _) (by split_ifs at step <;> omega)
  rwa [ux, vq]

variable [DecidableEq V]

/-- A degree-two vertex can be placed between its two neighbours in a
spanning path. When it is an endpoint, turn the prefix up to the second
neighbour, leaving that neighbour and the remaining suffix fixed. -/
theorem degree_rotation (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U univ) {x : V} (deg : (univ.filter (U x)).card = 2) :
    ∃ (r : V → ℕ) (p q : V), PathOrder U univ r ∧ r p + 1 = r x ∧ r x + 1 = r q ∧
      (∀ y, U x y ↔ y = p ∨ y = q) := by
  have two := deg.symm.trans_le (card_le_univ _)
  obtain ⟨r, ord, right⟩ : ∃ r, PathOrder U univ r ∧ r x + 1 < Fintype.card V := by
    obtain ⟨r, ord⟩ := path
    by_cases hr : r x + 1 < Fintype.card V
    · exact ⟨r, ord, hr⟩
    exact ⟨_, reverse_order sym ord, by unfold reverseRank; omega⟩
  obtain ⟨q, hq, next⟩ := ord.onto (r x + 1) (by rwa [card_univ])
  have xq := ord.next x (mem_univ _) q hq next.symm
  obtain ⟨p, pq, adj⟩ : ∃ p, p ≠ q ∧ (∀ y, U x y ↔ y = p ∨ y = q) := by
    obtain ⟨a, b, ab, pair⟩ := card_eq_two.mp deg
    have adj (y : V) : U x y ↔ y = a ∨ y = b := by
      simpa using Finset.ext_iff.mp pair y
    rcases (adj q).mp xq with rfl | rfl
    · exact ⟨b, ab.symm, fun y => (adj y).trans or_comm⟩
    exact ⟨a, ab, adj⟩
  by_cases first : r x = 0
  · have xp := (adj p).mpr (Or.inl rfl)
    have px : r p ≠ r x := fun eq => loopless x (ord.inj p (mem_univ _) x (mem_univ _) eq ▸ xp)
    have diff : r p ≠ r q := fun eq => pq (ord.inj p (mem_univ _) q hq eq)
    refine ⟨_, q, p, turn_prefix sym ord first xp, ?_, ?_, fun y => (adj y).trans or_comm⟩
    all_goals split_ifs <;> omega
  obtain ⟨u, hu, prev⟩ := ord.onto (r x - 1) (by rw [card_univ]; omega)
  have xu := (sym x u).mpr (ord.next u hu x (mem_univ _) (by omega))
  rcases (adj u).mp xu with rfl | rfl
  · exact ⟨r, u, q, ord, by omega, next.symm, adj⟩
  omega

end GPInterval.Rank.Pair
