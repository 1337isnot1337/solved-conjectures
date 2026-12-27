import GPComponentClique
import GPPathComponent

/-!
# At most three vertices behind two attachments

Any three-vertex graph without an isolated vertex is either a clique
or an induced path. An isolated vertex gives the older singleton case.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V]

/-- Deleting p and q may leave several components in X. -/
theorem traceable_three_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (X : Finset V) (p q : V)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty) (small : X.card ≤ 3)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  by_cases two : X.card ≤ 2
  · exact traceable_small_cut_spectrum U sym loopless path X p q pq px qx ne two cut t
  by_cases isolated : ∃ x ∈ X, ∀ y ∈ X, ¬ U x y
  · obtain ⟨x, hx, none⟩ := isolated
    refine traceable_small_cut_spectrum U sym loopless path {x} p q pq
      (fun h => px ((mem_singleton.mp h).symm ▸ hx))
      (fun h => qx ((mem_singleton.mp h).symm ▸ hx)) (singleton_nonempty _)
      (by simp) ?_ t
    intro a ha b ab
    obtain rfl := mem_singleton.mp ha
    exact .inr ((cut _ hx _ ab).resolve_left (fun hb => none _ hb ab))
  by_cases clique : Pair.Clique U X
  · exact traceable_clique_component_spectrum U sym loopless path X p q pq px qx ne cut clique t
  unfold Pair.Clique at clique
  push Not at clique
  obtain ⟨a, ha, c, hc, ac, miss⟩ := clique
  have h₁ := card_erase_add_one ha
  have h₂ := card_erase_add_one (mem_erase.mpr ⟨ac.symm, hc⟩ : c ∈ X.erase a)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show ((X.erase a).erase c).card = 1 by omega)
  have h := mem_erase.mp (show b ∈ (X.erase a).erase c by simp [hb])
  obtain ⟨ba, mb⟩ := mem_erase.mp h.2
  have bc := h.1
  have cases (v) (hv : v ∈ X) : v = a ∨ v = b ∨ v = c := by
    by_cases va : v = a
    · exact .inl va
    by_cases vc : v = c
    · exact .inr (.inr vc)
    have er : v ∈ (X.erase a).erase c := mem_erase.mpr ⟨vc, mem_erase.mpr ⟨va, hv⟩⟩
    exact .inr (.inl (by simpa [hb] using er))
  have ab : U a b := by
    by_contra absent
    apply isolated
    refine ⟨_, ha, fun v hv => ?_⟩
    rcases cases _ hv with rfl | rfl | rfl
    · exact loopless _
    · exact absent
    · exact miss
  have cb : U c b := by
    by_contra absent
    apply isolated
    refine ⟨_, hc, fun v hv => ?_⟩
    rcases cases _ hv with rfl | rfl | rfl
    · exact fun e => miss ((sym _ _).mp e)
    · exact absent
    · exact loopless _
  let r (v : V) : ℕ := if v = a then 0 else if v = b then 1 else 2
  have ra : r a = 0 := by simp [r]
  have rb : r b = 1 := by simp [r, ba]
  have rc : r c = 2 := by simp [r, ac.symm, bc.symm]
  have ord : PathOrder U X r := by
    constructor
    · intro v hv
      rcases cases _ hv with rfl | rfl | rfl <;> omega
    · intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact ⟨_, ha, ra⟩
      · exact ⟨_, mb, rb⟩
      · exact ⟨_, hc, rc⟩
    · intro v hv w hw eq
      rcases cases _ hv with rfl | rfl | rfl <;> rcases cases _ hw with rfl | rfl | rfl <;>
        first | rfl | omega
    · intro v hv w hw next
      rcases cases _ hv with rfl | rfl | rfl <;> rcases cases _ hw with rfl | rfl | rfl <;>
        first | exact ab | exact (sym _ _).mp cb | omega
  refine traceable_path_component_spectrum U sym loopless path X p q pq px qx ne cut ord ?_ t
  intro v hv w hw edge
  rcases cases _ hv with rfl | rfl | rfl <;> rcases cases _ hw with rfl | rfl | rfl <;>
    first | omega | exact (loopless _ edge).elim | exact (miss edge).elim |
      exact (miss ((sym _ _).mp edge)).elim

theorem traceable_three_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) (X : Finset V) (p q : V)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty) (small : X.card ≤ 3)
    (cut : ∀ x ∈ X, ∀ y, U x y → y ∈ X ∨ y = p ∨ y = q) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_three_cut_spectrum U sym loopless path X p q pq px qx ne small cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
