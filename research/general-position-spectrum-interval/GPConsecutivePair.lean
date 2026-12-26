import GPPairTransfer
import GPPairEnds
import GPPairSide

/-!
# Consecutive separating pairs on a Hamilton path

Deleting two consecutive vertices leaves two paths. If the remainder
is disconnected, those paths are anticomplete. A transfer from a
suitable orientation of one path fills the scores between the low
terminal-clique range and the anticomplete-ends range.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {p q : V} {i j : ℕ}

private theorem consecutive_base (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (pi : r p = i) (qi : r q = i+1)
    (span : i+j+2 = Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y) :
    Cut U (front r (i+1)) ∅ (front (reverseRank r) j) p q r ∧
      (front r (i+1)).erase p = front r i := by
  have same (x y) : x = y ↔ r x = r y := ⟨congrArg r, ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have ends (x) : x ∈ front (reverseRank r) j ↔ i+1 < r x := by
    rw [mem_front]
    have := lt x
    unfold reverseRank
    omega
  refine ⟨⟨sym, loopless, front_order ord _ (by omega), mem_front.mpr (by omega),
    by rw [pi, card_front ord _ (by omega)], by simp, ?_, by simp,
    by rw [mem_front]; omega, by simp, by rw [ends]; omega, ?_, by simp, ?_⟩, ?_⟩
  · exact disjoint_left.mpr fun x hx h => ((ends x).mp h).not_ge (mem_front.mp hx).le
  · intro x
    rw [mem_front, ends, same]
    omega
  · intro x hx y hy edge
    rw [same]
    have le := mem_front.mp hx
    have no : ¬ r x < i := fun h => sep _ (mem_front.mpr h) y hy edge
    omega
  ext x
  rw [mem_erase, mem_front, mem_front, Ne, same]
  omega

/-- If neither side is a clique we choose as the right side the one
whose longest terminal clique is at least as large as the other. -/
private def Preferred (U : Arcs V) (r : V → ℕ) (i j : ℕ) : Prop :=
  Clique U (front (reverseRank r) j) ∨
    ∃ a b, Gap U r i a ∧ Gap U (reverseRank r) j b ∧ a ≤ b

private theorem one_way (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (pi : r p = i) (qi : r q = i+1)
    (span : i+j+2 = Fintype.card V) (lj : 1 ≤ j)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (pref : Preferred U r i j) (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U univ)
    (bound : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨base, eq⟩ := consecutive_base sym loopless ord pi qi span sep
  have touch : ∃ x ∈ front r (i+1), U x q :=
    ⟨p, base.hp, ord.next p (mem_univ _) q (mem_univ _) (by omega)⟩
  have card := card_front (reverse_order sym ord) j (by omega)
  by_cases adj : ∃ x ∈ front (reverseRank r) j, U p x
  case neg =>
    have ne := card_pos.mp (lj.trans_eq card.symm)
    have cut := cut_without_contact base ne adj
    exact (cut_vertex_spectrum U sym loopless ⟨_, ord⟩ ⟨q, cut⟩ t).mpr ⟨lo, hi⟩
  rcases pref with cl | ⟨a, b, left, right, ab⟩
  · by_cases low : t ≤ j+2
    · exact terminal_low sym loopless ord (by omega) cl t lo low
    rw [clique_cap sym loopless cl] at bound
    exact transfer_clique base touch cl adj t (by omega) (by rw [eq]; omega)
  have ali := left.lo
  have ai := left.hi
  have bj := right.hi
  by_cases small : b = 2
  · have eqb : a = 2 := by omega
    subst a b
    exact anticomplete_scores U sym loopless ord i j ai bj (by omega) sep
      left.p3 right.p3 t lo bound
  by_cases low : t ≤ b+2
  · exact terminal_low sym loopless ord (by omega) right.cl t lo low
  by_cases high : a+1 + (b+1) ≤ t
  · exact anticomplete_band U sym loopless ord (by omega) sep ai bj left.p3 right.p3
      t ((Nat.add_le_add left.size right.size).trans high) bound
  obtain ⟨path, _, suffix⟩ := terminal_path sym ord (by omega) bj.le
  obtain ⟨F, o, lower, upper, ok⟩ := side_orientation sym loopless path
    (disjoint_left.mp base.aw base.hp) adj b (by omega) (by omega) (by
      intro u hu v hv
      exact right.cl _ ((suffix u).mpr (mem_filter.mp hu)) _ ((suffix v).mpr (mem_filter.mp hv)))
  have := left.big
  exact transfer_avoid base touch o ok t (by omega) (by rw [eq]; omega)

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset Pair

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}

/-- Deleting two consecutive vertices of a Hamilton path disconnects
the graph. Every integer from two through the transitive capacity then
occurs as the maximum general position size of an orientation. -/
theorem consecutive_pair_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (p q : V) (next : r p + 1 = r q)
    (cut : DisconnectedOn U ((univ.erase p).erase q)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  let i := r p
  let j := reverseRank r q
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have span : i+j+2 = Fintype.card V := by
    have := lt q
    unfold i j reverseRank
    omega
  have rev := reverse_order sym ord
  have cover : front r i ∪ front (reverseRank r) j = (univ.erase p).erase q := by
    ext x
    have same (u : V) : x = u ↔ r x = r u := ⟨congrArg r, ord.inj x (mem_univ _) u (mem_univ _)⟩
    have := lt x
    have := lt q
    simp only [mem_union, mem_front, mem_erase, mem_univ, and_true, Ne, same, i, j, reverseRank]
    omega
  rw [← cover] at cut
  obtain ⟨left, right, sep⟩ := split_paths ⟨_, front_order ord i (by omega)⟩
    ⟨_, front_order rev j (by omega)⟩ cut
  have dis : Disjoint (front r i) (front (reverseRank r) j) := by
    apply disjoint_left.mpr
    intro x h g
    have := mem_front.mp h
    have bound := mem_front.mp g
    unfold reverseRank at bound
    omega
  have ci := card_front ord i (by omega)
  have cj := card_front rev j (by omega)
  apply finish_pair sym loopless ord left right dis (by omega) sep t
  intro lo hi bound
  have back : reverseRank (reverseRank r) = r := by
    funext x
    have := lt x
    unfold reverseRank
    omega
  have pref : Preferred U r i j ∨ Preferred U (reverseRank r) j i := by
    unfold Preferred
    rw [back]
    by_cases l : Clique U (front r i)
    · exact .inr (.inl l)
    by_cases w : Clique U (front (reverseRank r) j)
    · exact .inl (.inl w)
    obtain ⟨a, ha⟩ := first_gap sym loopless ord (by omega) l
    obtain ⟨b, hb⟩ := first_gap sym loopless rev (by omega) w
    exact (le_total a b).imp (fun h => .inr ⟨a, b, ha, hb, h⟩)
      (fun h => .inr ⟨b, a, hb, ha, h⟩)
  rcases pref with h | h
  · exact one_way sym loopless ord rfl next.symm span
      ((card_pos.mpr right).trans_eq cj) sep h t lo hi bound
  have qp : reverseRank r p = j+1 := by unfold j reverseRank; have := lt q; omega
  refine one_way sym loopless rev rfl qp (by omega : j+i+2 = Fintype.card V)
    ((card_pos.mpr left).trans_eq ci) ?_ h t lo hi ?_
  · rw [back]
    exact fun x hx y hy edge => sep y hy x hx ((sym x y).mp edge)
  rw [back, add_comm]
  exact bound

theorem consecutive_pair_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (p q : V) (next : r p + 1 = r q)
    (cut : DisconnectedOn U ((univ.erase p).erase q)) : Interval U := by
  intro D E od oe t lo hi
  have spec := consecutive_pair_spectrum U sym loopless ord p q next cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
