import GPHamiltonianCut

/-!
# A detour across a degree-two vertex

In a spanning path with consecutive vertices p, x, q, a crossing edge
from a at or before p to b at or after q lets us traverse the interval
from a to b with x omitted. Both old segments run backwards.
-/

namespace GPInterval.Rank.Pair
open Finset

/-- The detour begins at p and ends at q. The omitted vertices are x and
the two outer segments strictly beyond the endpoints of the crossing edge. -/
theorem degree_detour {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {p x q a b : V} (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r)
    (px : r p + 1 = r x) (xq : r x + 1 = r q) (ap : r a ≤ r p) (qb : r q ≤ r b)
    (edge : U a b) :
    let H := insert x (front r (r a) ∪ front (reverseRank r) (reverseRank r b))
    ∃ s, PathOrder U (univ \ H) s ∧ s p = 0 ∧ s q + 1 = (univ \ H).card := by
  intro H
  let A := univ \ H
  let s (y : V) := if r y ≤ r p then r p - r y else r p + 1 - r a + (r b - r y)
  have bound (y : V) : r y < Fintype.card V := by simpa using ord.lt y (mem_univ _)
  have inside (y : V) : y ∈ A ↔ r a ≤ r y ∧ r y ≤ r b ∧ r y ≠ r x := by
    have same : y = x ↔ r y = r x :=
      ⟨congrArg r, ord.inj y (mem_univ _) x (mem_univ _)⟩
    simp only [A, H, mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_front,
      same, reverseRank]
    have := bound y
    have := bound b
    omega
  have lt (y : V) (hy : y ∈ A) : s y < r b - r a := by
    have := (inside y).mp hy
    unfold s
    split <;> omega
  have onto (i : ℕ) (hi : i < r b - r a) : ∃ y ∈ A, s y = i := by
    have := bound b
    by_cases first : i ≤ r p - r a
    · obtain ⟨y, _, ry⟩ := ord.onto (r p - i) (by rw [card_univ]; omega)
      exact ⟨y, (inside y).mpr (by omega), by unfold s; split <;> omega⟩
    obtain ⟨y, _, ry⟩ := ord.onto (r b - (i - (r p + 1 - r a))) (by rw [card_univ]; omega)
    exact ⟨y, (inside y).mpr (by omega), by unfold s; split <;> omega⟩
  have inj (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ A) (eq : s u = s v) : u = v := by
    have := (inside u).mp hu
    have := (inside v).mp hv
    apply ord.inj u (mem_univ _) v (mem_univ _)
    unfold s at eq
    split_ifs at eq <;> omega
  have size : A.card = r b - r a :=
    (card_bij (s := A) (t := range (r b - r a)) (fun y _ => s y)
      (fun y hy => mem_range.mpr (lt y hy)) inj
      (fun i hi => let ⟨y, hy, eq⟩ := onto i (mem_range.mp hi); ⟨y, hy, eq⟩)).trans (card_range _)
  change ∃ f, PathOrder U A f ∧ f p = 0 ∧ f q + 1 = A.card
  refine ⟨s, ⟨by rwa [size], by rwa [size], inj, ?_⟩, by simp [s], ?_⟩
  · intro u hu v hv step
    by_cases old : r v + 1 = r u
    · exact (sym _ _).mpr (ord.next v (mem_univ _) u (mem_univ _) old)
    have := (inside u).mp hu
    have := (inside v).mp hv
    have jump : r u = r a ∧ r v = r b := by
      unfold s at step
      split_ifs at step <;> omega
    rw [ord.inj u (mem_univ _) a (mem_univ _) jump.1,
      ord.inj v (mem_univ _) b (mem_univ _) jump.2]
    exact edge
  rw [size]
  unfold s
  split <;> omega

end GPInterval.Rank.Pair
