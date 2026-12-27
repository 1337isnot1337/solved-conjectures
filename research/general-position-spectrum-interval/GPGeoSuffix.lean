import GPGeoTerminal

/-! # Cut vertices in a suffix of a Hamilton order -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {r : V → ℕ} {H : Finset V} {e : V}

/-- The capacity of any Hamilton suffix with a cut vertex is a score.
In particular, every suffix of a missing capacity must remain connected
after the deletion of any one vertex. Reversing the order gives the
same conclusion for prefixes. -/
theorem suffix_cut_score (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (ord : PathOrder U univ r) (suffix : ∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x)
    (eh : e ∈ H) (cut : DisconnectedOn U (H.erase e)) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  classical
  by_cases comp : ∃ D, Orients U D ∧ TransitiveOn D H
  · obtain ⟨D, o, tr⟩ := comp
    have eq : cap U H = H.card :=
      le_antisymm (capacity_le_card U H) (trans_bound o (Subset.refl _) tr)
    obtain ⟨_, a, ha, _⟩ := cut
    have pos := card_pos.mpr (show (H.erase e).Nonempty from ⟨a, ha⟩)
    have := card_erase_add_one eh
    rw [eq]
    exact suffix_comparability_band U sym loopless ord H suffix ⟨D, o, tr⟩ H.card
      (by omega) le_rfl
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ x)
  have inside : HasPath U H := by
    refine ⟨_, middle_order ord H (Fintype.card V - H.card) (Fintype.card V)
      (Nat.sub_le ..) le_rfl ?_⟩
    intro x
    rw [suffix, and_iff_left (lt x)]
  have outside : HasPath U (univ \ H) := by
    have eq : univ \ H = front r (Fintype.card V - H.card) := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and, suffix, not_le, mem_front]
    rw [eq]
    exact ⟨_, front_order ord _ (Nat.sub_le ..)⟩
  apply terminal_cut sym loopless outside _ comp eh cut
  rintro ⟨C, a, ha, b, hb, ac, bc, side⟩
  let A := H.filter (fun x => x ∈ C)
  have sub : A ⊆ H := filter_subset _ _
  have ne : A ≠ H := fun eq => bc (mem_filter.mp (show b ∈ A from eq.symm ▸ hb)).2
  obtain ⟨x, hx, y, hy, out, edge⟩ :=
    path_connected sym inside A sub ⟨a, mem_filter.mpr ⟨ha, ac⟩⟩ ne
  exact out (mem_filter.mpr ⟨hy, (side x (sub hx) y hy edge).mp (mem_filter.mp hx).2⟩)

end GPInterval.Rank.Pair
