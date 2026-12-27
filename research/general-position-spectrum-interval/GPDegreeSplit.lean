import GPHamiltonianCut

/-!
# Splitting a target score between opposite ends of a path

Choose the shortest prefix at each end attaining its share of the
target. An edge between them would have strictly smaller preceding
capacities on both sides, contradicting the crossing bound.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U D : Arcs V} {r : V → ℕ} {i j k : ℕ}

/-- The shortest prefix reaching a prescribed capacity attains it
exactly. Every vertex in it has strictly less capacity preceding it. -/
private theorem first_capacity (ord : PathOrder U univ r) (o : Orients U D)
    (size : i ≤ Fintype.card V) (a : ℕ) (hi : a ≤ cap U (front r i)) :
    ∃ m, a ≤ m ∧ m ≤ i ∧ cap U (front r m) = a ∧
      ∀ x ∈ front r m, cap U (front r (r x)) < a := by
  classical
  have ex : ∃ n, a ≤ cap U (front r n) := ⟨i, hi⟩
  let m := Nat.find ex
  have mi : m ≤ i := Nat.find_min' ex hi
  have md := mi.trans size
  obtain ⟨s, sm, eq⟩ := prefix_cut ord o m a md (Nat.find_spec ex)
  have ms : m ≤ s := Nat.find_min' ex eq.ge
  rw [sm.antisymm ms] at eq
  obtain ⟨_, _, sub, _, _, card⟩ := cap_attained U D o (front r m)
  refine ⟨m, ?_, mi, eq, fun _ hx => lt_of_not_ge (Nat.find_min ex (mem_front.mp hx))⟩
  have := (card_le_card sub).trans_eq (card_front ord m md)
  omega

/-- The two initial clique lengths suffice when the next step on
each side breaks completeness. -/
theorem degree_split_at {l w : ℕ} (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (span : i + j ≤ Fintype.card V)
    (L : Gap U r i l) (W : Gap U (reverseRank r) j w) (t : ℕ) (lo : l+w+2 ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j))
    (far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, U a b →
      t ≤ cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 1) :
    ∃ D, Orients U D ∧ score D = t := by
  have rev := reverse_order sym ord
  have := L.big
  have := W.big
  let a := min (t-(w+1)) (cap U (front r i))
  have al : l+1 ≤ a := by unfold a; omega
  have wr : w+1 ≤ t-a := by unfold a; omega
  have right_bound : t-a ≤ cap U (front (reverseRank r) j) := by unfold a; omega
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨m, am, mi, ca, beforeL⟩ :=
    first_capacity ord o (show i ≤ Fintype.card V by omega) a (min_le_right _ _)
  obtain ⟨n, bn, nj, cb, beforeW⟩ :=
    first_capacity rev o (show j ≤ Fintype.card V by omega) (t-a) right_bound
  have sep : ∀ x ∈ front r m, ∀ y ∈ front (reverseRank r) n, ¬ U x y := by
    intro x hx y hy e
    have := far x (mem_front.mpr ((mem_front.mp hx).trans_le mi))
      y (mem_front.mpr ((mem_front.mp hy).trans_le nj)) e
    have := beforeL x hx
    have := beforeW y hy
    omega
  exact anticomplete_band U sym loopless ord (by omega) sep (al.trans am) (wr.trans bn)
    L.p3 W.p3 t ((Nat.add_le_add L.size W.size).trans (by omega)) (by omega)

/-- A common upper bound k on clique size permits the two initial
noncomplete segments to fit in a total budget of at least 2k+2. -/
theorem degree_split (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (span : i + j ≤ Fintype.card V)
    (bound : ∀ H, Clique U H → H.card ≤ k)
    (left : ¬ Clique U (front r i)) (right : ¬ Clique U (front (reverseRank r) j))
    (t : ℕ) (lo : 2*k+2 ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j))
    (far : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, U a b →
      t ≤ cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 1) :
    ∃ D, Orients U D ∧ score D = t := by
  have rev := reverse_order sym ord
  obtain ⟨l, L⟩ := first_gap sym loopless ord (by omega) left
  obtain ⟨w, W⟩ := first_gap sym loopless rev (by omega) right
  have li := L.hi
  have wj := W.hi
  have lk := bound _ L.cl
  have wk := bound _ W.cl
  rw [card_front ord l (by omega)] at lk
  rw [card_front rev w (by omega)] at wk
  exact degree_split_at sym loopless ord span L W t (by omega) hi far

end GPInterval.Rank.Pair
