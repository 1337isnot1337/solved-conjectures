import GPTwinFull
import GPDegreeFull

/-!
# A separating pair with a component of order at most two

It is enough that a nonempty set of at most two vertices have all
outside neighbours among the given pair. Each vertex of the set either
has degree at most two or meets all three possible neighbours.
-/

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem low_degree (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (big : 2 ≤ Fintype.card V)
    (x : V) (small : (univ.filter (U x)).card ≤ 2) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  rcases lt_or_eq_of_le small with one | two
  · have pos : 0 < (univ.filter (U x)).card := by
      obtain ⟨r, ord⟩ := path
      apply card_pos.mpr
      by_cases zero : r x = 0
      · obtain ⟨y,hy,ry⟩ := ord.onto 1 (by rw [card_univ]; omega)
        exact ⟨y, mem_filter.mpr ⟨hy, ord.next x (mem_univ _) y hy (by omega)⟩⟩
      have := ord.lt x (mem_univ _)
      obtain ⟨y,hy,ry⟩ := ord.onto (r x - 1) (by omega)
      exact ⟨y, mem_filter.mpr ⟨hy, (sym _ _).mp (ord.next y hy x (mem_univ _) (by omega))⟩⟩
    obtain ⟨p,hp⟩ := card_eq_one.mp (show (univ.filter (U x)).card = 1 by omega)
    exact traceable_leaf_spectrum U sym loopless path
      ⟨x,p,fun y => by simpa using Finset.ext_iff.mp hp y⟩ t
  exact traceable_degree_two_spectrum U sym loopless path ⟨x,two⟩ t

/-- A component of order one or two after deleting p,q suffices.
Connectedness of the specified small set is unnecessary. -/
theorem traceable_small_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (X : Finset V) (p q : V)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty) (small : X.card ≤ 2)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  by_cases h : ∃ x, (univ.filter (U x)).card ≤ 2
  · obtain ⟨x,hx⟩ := h
    exact low_degree U sym loopless path ((card_pair pq).symm.trans_le (card_le_univ _)) x hx t
  apply traceable_ear_spectrum U sym loopless path X p q ne _ t
  refine ⟨?_, px, qx, pq⟩
  intro x hx y
  have sub : univ.filter (U x) ⊆ insert p (insert q (X.erase x)) := by
    intro v hv
    have e := (mem_filter.mp hv).2
    have vx : v ≠ x := fun eq => loopless x (eq ▸ e)
    simp only [mem_insert, mem_erase]
    rcases cut x hx v e with hv | hp | hq
    · exact .inr (.inr ⟨vx,hv⟩)
    · exact .inl hp
    · exact .inr (.inl hq)
  have eq := eq_of_subset_of_card_le sub (by
    have := card_erase_add_one hx
    have := card_insert_le p (insert q (X.erase x))
    have := card_insert_le q (X.erase x)
    have : 2 < (univ.filter (U x)).card := lt_of_not_ge fun le => h ⟨x,le⟩
    omega)
  have := Finset.ext_iff.mp eq y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase] at this
  rw [this]
  exact (or_assoc.symm.trans (or_comm.trans (or_congr_left and_comm)))

theorem traceable_small_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (X : Finset V) (p q : V)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty) (small : X.card ≤ 2)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_small_cut_spectrum U sym loopless path X p q pq px qx ne small cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
