import StarFirstAnyDefs

/-!
# Reciprocal pairs at the middle split

Every coordinate has a target. In the absence of a directed path on
three distinct coordinates, taking the unique target gives an involution.
A transversal of the resulting pairs is free at the product threshold.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n b A B D L : ℕ} {R : Finset (Fin r → Fin n)}

/-- Pairing by the unique arrow out of each vertex. -/
structure Mates (R : Finset (Fin r → Fin n)) (D : ℕ) where
  mate : Fin r → Fin r
  rev : Function.Involutive mate
  arrow : ∀ x, mate x ∈ K R D x
  unique : ∀ {x y}, y ∈ K R D x → y = mate x

/-- If every path of length two returns to its start, the arrows
are exactly the two directions of the pairs. -/
theorem mates_exist (h : Hyp R b b A B) (f : Facts R b b A B)
    (stop : ∀ x y z : Fin r, y ≠ x → z ≠ y → z ≠ x → y ∈ K R (A*B) x →
      z ∈ K R (A*B) y → False) :
    Nonempty (Mates R (A*B)) := by
  have sent (x : Fin r) : ∃ y, y ∈ K R (A*B) x := by
    by_cases ok : Eligible R A x
    · exact card_pos.mp ((Nat.succ_pos _).trans_le (f.lower x ok))
    unfold Eligible at ok
    push Not at ok
    obtain ⟨y, ne, price⟩ := ok
    exact ⟨y, mem_K.mpr ⟨ne, price.trans (Nat.le_mul_of_pos_right A h.bpos.le)⟩⟩
  choose m arrow using sent
  have back {x y : Fin r} (xy : y ∈ K R (A*B) x) : m y = x := by
    by_contra ne
    exact stop x y (m y) (mem_K.mp xy).1 (mem_K.mp (arrow y)).1 ne xy (arrow y)
  have rev : Function.Involutive m := fun x => back (arrow x)
  exact ⟨⟨m, rev, arrow, fun {x y} xy => rev.injective ((back xy).trans (rev x).symm)⟩⟩

namespace Mates

variable (p : Mates R D)

theorem diff (x : Fin r) : p.mate x ≠ x := (mem_K.mp (p.arrow x)).1

/-- Fewer than b points leave at least one of the b pairs untouched. -/
theorem untouched (size : r = b+b) {S : Finset (Fin r)} (small : S.card < b) :
    ∃ x, x ∉ S ∧ p.mate x ∉ S := by
  have cap := card_union_le S (S.image p.mate)
  rw [card_image_of_injective _ p.rev.injective] at cap
  have lt : (S ∪ S.image p.mate).card < (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, _, out⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨x, fun hx => out (mem_union_left _ hx), fun hx => out (mem_union_right _ ?_)⟩
  exact mem_image.mpr ⟨p.mate x, hx, p.rev x⟩

/-- Choose k points from distinct pairs, avoiding one prescribed pair. -/
theorem transversal (size : r = b+b) (x : Fin r) {k : ℕ} (small : k < b) :
    ∃ T : Finset (Fin r), T.card = k ∧ x ∉ T ∧ p.mate x ∉ T ∧
      ∀ y ∈ T, p.mate y ∉ T := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨T, count, hx, hm, sep⟩ := ih (by omega)
    have lt : (insert x T).card < b := by rw [card_insert_of_notMem hx, count]; exact small
    obtain ⟨z, fresh, other⟩ := p.untouched size lt
    have zt : z ∉ T := fun hz => fresh (mem_insert_of_mem hz)
    have mt : p.mate z ∉ T := fun hz => other (mem_insert_of_mem hz)
    refine ⟨insert z T, by rw [card_insert_of_notMem zt, count], ?_, ?_, ?_⟩
    · exact fun h => fresh (mem_insert.mpr (Or.inl ((mem_insert.mp h).resolve_right hx).symm))
    · intro h
      have eq := (mem_insert.mp h).resolve_right hm
      exact other (mem_insert.mpr (Or.inl ((congrArg p.mate eq.symm).trans (p.rev x))))
    intro y hy hmy
    rcases mem_insert.mp hy with rfl | yt
    · exact mt ((mem_insert.mp hmy).resolve_left (p.diff _))
    have eq := (mem_insert.mp hmy).resolve_right (sep _ yt)
    exact mt (((congrArg p.mate eq.symm).trans (p.rev y)).symm ▸ yt)

/-- A safe set at the product threshold contains the mate of each member. -/
theorem closed {S : Finset (Fin r)} (good : safe R D S) {x : Fin r} (hx : x ∈ S) :
    p.mate x ∈ S := by
  by_contra missing
  have back := p.arrow (p.mate x)
  rw [p.rev x] at back
  exact arrow_out back good missing hx

/-- Any transversal is free at the product threshold. -/
theorem free {T : Finset (Fin r)} (sep : ∀ x ∈ T, p.mate x ∉ T) : Free R D T := by
  intro S sub ne good
  obtain ⟨x, hx⟩ := ne
  exact sep x (sub hx) (sub (p.closed good hx))

/-- A transversal of the other pairs, together with the given pair,
has b+1 points. Its only possible nonempty safe subset is the pair. -/
theorem safe_pair (h : Hyp R b b A B) (m : Mates R (A*B)) (x : Fin r) :
    safe R (A*B) {x, m.mate x} := by
  have hb := h.low
  obtain ⟨T, count, hx, hm, sep⟩ := m.transversal h.size x (show b-1 < b by omega)
  let U : Finset (Fin r) := insert x (insert (m.mate x) T)
  have card : U.card = b+1 := by
    have out : x ∉ insert (m.mate x) T := by simp [hx, (m.diff x).symm]
    unfold U
    rw [card_insert_of_notMem out, card_insert_of_notMem hm]
    omega
  have size := h.size
  have large : n^(r-U.card) * (A*B)^U.card < R.card := by
    rw [card, show r-(b+1) = r-b-1 by omega]
    exact h.ld
  obtain ⟨S, sub, ne, good⟩ := Stars.Nested.safe_piece large
  have inside : S ⊆ {x, m.mate x} := by
    intro y hy
    have step : ∀ z ∈ S, z = x ∨ z = m.mate x ∨ z ∈ T := by
      intro z hz
      simpa only [U, mem_insert] using sub hz
    simp only [mem_insert, mem_singleton]
    rcases step y hy with eq | eq | yt
    · exact Or.inl eq
    · exact Or.inr eq
    rcases step _ (m.closed good hy) with eq | eq | mt
    · exact Or.inr ((m.rev y).symm.trans (congrArg m.mate eq))
    · exact Or.inl (m.rev.injective eq)
    exact (sep y yt mt).elim
  have xs : x ∈ S := by
    obtain ⟨y, hy⟩ := ne
    rcases mem_insert.mp (inside hy) with eq | eq
    · exact eq ▸ hy
    have mate := mem_singleton.mp eq
    have both := m.closed good hy
    rwa [mate, m.rev x] at both
  have same := Subset.antisymm inside (insert_subset_iff.mpr
    ⟨xs, singleton_subset_iff.mpr (m.closed good xs)⟩)
  exact same ▸ good

/-- If every safe b-set avoids complete pairs, a smaller safe set
cannot be enlarged to that size by adding a positive number of pairs. -/
theorem padding (size : r = b+b) (pair : ∀ x, safe R L {x,p.mate x})
    (no : ∀ U : Finset (Fin r), U.card = b → safe R L U → ∀ x ∈ U, p.mate x ∉ U)
    {k : ℕ} {S : Finset (Fin r)} (good : safe R L S) (count : S.card + 2*k = b) :
    k = 0 ∧ ∀ x ∈ S, p.mate x ∉ S := by
  induction k generalizing S with
  | zero => exact ⟨rfl, no S (by omega) good⟩
  | succ k ih =>
    obtain ⟨x, hx, hm⟩ := p.untouched size (show S.card < b by omega)
    have more := Stars.Nested.safe_union (pair x) good
    have apart : Disjoint ({x, p.mate x} : Finset (Fin r)) S := by
      simp [hx, hm]
    have new : (({x,p.mate x} : Finset (Fin r)) ∪ S).card + 2*k = b := by
      rw [card_union_of_disjoint apart, card_pair (p.diff x).symm]
      omega
    have sep := (ih more new).2
    exact (sep x (mem_union_left _ (mem_insert_self ..))
      (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))).elim

end Mates
end Stars.FirstAny
