import GPLongCases

/-!
# Anticomplete noncomplete ends of a Hamilton path

The two first noncomplete prefixes suffice for large targets. To handle
smaller targets, balance the first clique and the two vertices following
it against a portion of the opposite clique. A reordering of the first
noncomplete prefix preserves the two given end segments as sets.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
  {r : V → ℕ} {t i j : ℕ}

private theorem short_ends (m : MissingDegree U t) (ord : PathOrder U univ r)
    (span : i + j ≤ Fintype.card V)
    (left : ¬ Clique U (front r i)) (right : ¬ Clique U (front (reverseRank r) j))
    (sep : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, ¬ U a b)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ l, 2 ≤ l ∧ l < i ∧ l + 3 ≤ t ∧ Clique U (front r l) ∧
      ¬ Clique U (front r (l+1)) ∧ Clique U (front (reverseRank r) (t-l-2)) ∧
      ∀ a ∈ front r (l+1), ∀ b ∈ front (reverseRank r) (t-l-2), ¬ U a b := by
  have rev := reverse_order m.sym ord
  obtain ⟨l, L⟩ := first_gap m.sym m.loopless ord (by omega) left
  obtain ⟨w, W⟩ := first_gap m.sym m.loopless rev (by omega) right
  by_cases split : l + w + 2 ≤ t
  · exfalso
    exact m.miss (degree_split_at m.sym m.loopless ord span L W t split hi
      fun a ha b hb e => (sep a ha b hb e).elim)
  have li := L.hi
  have wj := W.hi
  refine ⟨l, L.lo, li, ?_, L.cl, ?_, ?_, ?_⟩
  · by_contra! small
    have := m.low
    have := m.size
    apply m.miss
    refine terminal_low m.sym m.loopless rev (k := t-2) (by omega) ?_ t (by omega) (by omega)
    have back : reverseRank (reverseRank r) = r := by
      funext a
      have h : r a < Fintype.card V := by simpa using ord.lt a (mem_univ _)
      unfold reverseRank
      omega
    rw [back]
    exact fun a ha b hb => L.cl a (mem_front.mpr (by have := mem_front.mp ha; omega))
      b (mem_front.mpr (by have := mem_front.mp hb; omega))
  · intro cl
    obtain ⟨a, ha, _, _, b, hb, _, _, ne, gap⟩ := L.p3
    exact gap (cl a ha b hb ne)
  · have sub : front (reverseRank r) (t-l-2) ⊆ front (reverseRank r) w :=
      fun _ hb => mem_front.mpr ((mem_front.mp hb).trans_le (by omega))
    exact fun a ha b hb => W.cl a (sub ha) b (sub hb)
  intro a ha b hb
  exact sep a (mem_front.mpr ((mem_front.mp ha).trans_le li)) b
    (mem_front.mpr ((mem_front.mp hb).trans_le (by omega)))

omit [DecidableEq V] in
private theorem preserve_ends (span : i + j ≤ Fintype.card V)
    (f : Equiv.Perm V) (keep : ∀ b, i ≤ r b → f b = b) :
    front (fun b => r (f b)) i = front r i ∧
    front (reverseRank (fun b => r (f b))) j = front (reverseRank r) j := by
  have dichotomy (b : V) : r (f b) = r b ∨ r (f b) < i ∧ r b < i := by
    by_cases hi : i ≤ r b
    · exact .inl (congrArg r (keep b hi))
    refine .inr ⟨?_, lt_of_not_ge hi⟩
    by_contra! late
    have := f.injective (keep (f b) late)
    exact hi (this ▸ late)
  constructor
  · ext b
    simp only [mem_front]
    rcases dichotomy b with eq | ⟨_, _⟩ <;> omega
  ext b
  simp only [mem_front, reverseRank]
  rcases dichotomy b with eq | ⟨_, _⟩ <;> omega

/-- A missing score cannot lie below the combined capacities of two
anticomplete noncomplete end segments of a Hamilton path. -/
theorem end_segments (m : MissingDegree U t) (ord : PathOrder U univ r)
    (span : i + j ≤ Fintype.card V)
    (left : ¬ Clique U (front r i)) (right : ¬ Clique U (front (reverseRank r) j))
    (sep : ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, ¬ U a b)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) : False := by
  obtain ⟨l, lo, li, fit, cl, stop, dl, apart⟩ := short_ends m ord span left right sep hi
  refine long_terminal_contacts m ord lo fit cl stop dl apart ?_
  intro a y ra ry w z h wc zc hc aw az edge wh zh
  obtain ⟨f, step, keep, first, second, third⟩ :=
    permute_front ord (show r a + 1 = r y by omega) (by rwa [ra])
      w z h (by omega) (by omega) (by omega) aw az edge wh zh
  obtain ⟨L, R⟩ := preserve_ends (r := r) span f (fun b hb => keep b (by omega))
  rw [← L, ← R] at sep hi
  rw [← L] at left
  rw [← R] at right
  obtain ⟨_, lo', _, fit', cl', _, dl', apart'⟩ :=
    short_ends m step span left right sep hi
  exact long_early_gap m step lo' fit' cl' dl' apart' first second third az

end GPInterval.Rank.Pair
