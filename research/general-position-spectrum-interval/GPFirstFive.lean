import GPEndParity

/-!
# Necessary end edges for a missing score of five

The first five vertices have a transitive orientation by rank parity
unless their endpoints are adjacent. The first three form an induced
path, so a missing five also forces an edge from them to the last vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

theorem first_five {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x) (size : 5 ≤ Fintype.card V)
    (miss : ¬ ∃ D, Orients U D ∧ score D = 5) :
    (∃ a b, r a = 0 ∧ r b = 4 ∧ U a b) ∧
    (∃ a b, r a ≤ 2 ∧ r b + 1 = Fintype.card V ∧ U a b) := by
  constructor
  · by_contra none
    have parity (x : V) (hx : x ∈ front r 5) (y : V) (hy : y ∈ front r 5) (xy : U x y) :
        r x % 2 ≠ r y % 2 := by
      have := mem_front.mp hx
      have := mem_front.mp hy
      have fwd : ¬ (r x = 0 ∧ r y = 4) := fun e => none ⟨x,y,e.1,e.2,xy⟩
      have rev : ¬ (r y = 0 ∧ r x = 4) := fun e => none ⟨y,x,e.1,e.2,(sym x y).mp xy⟩
      exact rank_parity sym loopless ord tri x y (by omega) xy
    obtain ⟨D, o, dec, _⟩ := key_order sym loopless (fun x => r x % 2)
    have tr : TransitiveOn D (front r 5) := by
      intro x hx y hy z hz xy yz
      have := parity x hx y hy ((o x y).1 xy)
      have := parity y hy z hz ((o y z).1 yz)
      have := dec x y xy
      have := dec y z yz
      omega
    have sz := card_front ord 5 size
    apply miss
    refine suffix_comparability_band U sym loopless (reverse_order sym ord) (front r 5)
      ?_ ⟨D, o, tr⟩ 5 (by decide) sz.ge
    intro x
    have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
    rw [mem_front, sz]
    unfold reverseRank
    omega
  by_contra none
  apply miss
  refine end_five sym loopless ord size ?_ ?_
  · obtain ⟨a, ha, ra⟩ := ord.onto 0 (by rw [card_univ]; omega)
    obtain ⟨b, hb, rb⟩ := ord.onto 1 (by rw [card_univ]; omega)
    obtain ⟨c, hc, rc⟩ := ord.onto 2 (by rw [card_univ]; omega)
    have ab := ord.next a ha b hb (by omega)
    have bc := ord.next b hb c hc (by omega)
    exact ⟨a, mem_front.mpr (by omega), b, mem_front.mpr (by omega), c,
      mem_front.mpr (by omega), ab, bc, fun e => by rw [e] at ra; omega,
      fun ac => tri a b c ab bc ((sym _ _).mp ac)⟩
  intro a ha b hb ab
  have := mem_front.mp ha
  have last := mem_front.mp hb
  have lt : r b < Fintype.card V := by simpa using ord.lt b (mem_univ _)
  unfold reverseRank at last
  exact none ⟨a,b,by omega,by omega,ab⟩

end GPInterval.Rank.Pair
