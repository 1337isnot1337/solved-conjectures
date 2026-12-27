import GPTopSelect

/-!
# Optimizing at a vertex of the terminal set

First maximize the number of outgoing arcs from v within J. Among
maximizers use the geodesic potential on J in the same orientation.
Making a selected vertex other than v a sink preserves both the
prescribed exterior and all outgoing arcs from v.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {t : ℕ}
    {J B S : Finset V} {e v : V} {r : V → ℕ}

/-- All selected neighbours receive an arc from v, and no selected
vertex lies internally on a geodesic from v within J. -/
theorem crossing_choice (ctx : Exterior U t J B) (he : e ∈ B)
    (d : Initial U t J B e r D) (vj : v ∈ J) :
    ∃ E S, Initial U t J B e r E ∧ General E S ∧ t < S.card ∧
      (∀ x ∈ S ∩ J, x ≠ v → U v x → E v x) ∧
      (∀ x ∈ S ∩ J, ∀ y ∈ J, v ≠ x → x ≠ y → v ≠ y → ¬ Between (restricted E J) v x y) := by
  classical
  let sends (E : Arcs V) := univ.filter (restricted E J v)
  let P := Initial U t J B e r
  obtain ⟨A, ha, maximum⟩ := exists_max_image (univ.filter P) (fun E => (sends E).card)
    ⟨D, mem_filter.mpr ⟨mem_univ _, d⟩⟩
  let Best (E : Arcs V) := P E ∧ (sends E).card = (sends A).card
  obtain ⟨E, ⟨init, maxE⟩, potential⟩ :=
    geo_potential J v Best ⟨A, (mem_filter.mp ha).2, rfl⟩
  obtain ⟨S, g, size⟩ := score_max E
  have big : t < S.card := size.symm ▸ lt_of_le_of_ne init.high (ctx.miss E init.o).symm
  have move (x : V) (hx : x ∈ S ∩ J) (xv : x ≠ v) :
      ∃ F, Best F ∧ Outside E F x ∧ (∀ z, ¬ F x z) ∧ sends E = sends F := by
    obtain ⟨F, next, same, sink⟩ := init.sink ctx he g big hx
    have eq : sends E = sends F := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨all, arc, vj', aj⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨all, ?_, vj', aj⟩
        by_cases ax : a = x
        · subst a
          exact ((next.o v x).2.2 ((init.o v x).1 arc)).resolve_right (sink v)
        exact (same v a xv.symm ax).mp arc
      rw [maxE]
      exact maximum F (mem_filter.mpr ⟨mem_univ _, next⟩)
    exact ⟨F, ⟨next, by rw [← eq, maxE]⟩, same, sink, eq⟩
  refine ⟨E, S, init, g, big, ?_, ?_⟩
  · intro x hx xv edge
    obtain ⟨F, ⟨next, _⟩, _, sink, eq⟩ := move x hx xv
    have fx := ((next.o v x).2.2 edge).resolve_right (sink v)
    have mem : x ∈ sends F := mem_filter.mpr ⟨mem_univ _, fx, vj, inter_subset_right hx⟩
    rw [← eq] at mem
    exact (mem_filter.mp mem).2.1
  intro x hx y yj vx
  obtain ⟨F, best, same, sink, _⟩ := move x hx vx.symm
  exact potential x (inter_subset_right hx) F best same sink y yj vx

end GPInterval.Rank.Pair.Top
