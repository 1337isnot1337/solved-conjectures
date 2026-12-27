import GPTwinSmall
import GPPathComponentPair
import GPMiddleOutside
import GPMiddleReposition
import GPMiddle

/-!
# An induced path component after deleting two vertices

A missing score forces both ends of the path to meet both attachments.
Put the path between the attachments in a spanning order. The separated
middle theorem handles scores up to the exterior capacity. Above that
capacity the exterior cannot contain an induced three-vertex path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {X : Finset V}
    {s : V → ℕ} {t : ℕ} {x p q : V}

private theorem small_neighbourhood (m : MissingDegree U t) (path : HasPath U univ)
    (pq : p ≠ q) (px : p ≠ x) (qx : q ≠ x) (adj : ∀ y, U x y → y = p ∨ y = q) :
    False := by
  classical
  apply m.miss
  refine (traceable_small_cut_spectrum U m.sym m.loopless path {x} p q pq
    (by simp [px]) (by simp [qx]) (singleton_nonempty x) (by simp) ?_ t).mpr
      ⟨(by decide : 2 ≤ 5).trans m.low, m.high.le⟩
  intro z hz y e
  rw [mem_singleton.mp hz] at e
  exact .inr (adj y e)

/-- Each endpoint has a single neighbour on the path. If it misses
an attachment, it has at most two neighbours in the whole graph. -/
private theorem endpoint_contacts (m : MissingDegree U t) (path : HasPath U univ)
    (px : p ∉ X) (qx : q ∉ X) (size : 2 ≤ X.card)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z)
    (hx : x ∈ X) (ending : s x = 0 ∨ s x + 1 = X.card) :
    U x p ∧ U x q := by
  let k := if s x = 0 then 1 else X.card - 2
  obtain ⟨a, ha, atA⟩ := ord.onto k (by unfold k; split <;> omega)
  have ax : a ≠ x := by
    rintro rfl
    unfold k at atA
    split at atA <;> omega
  have only (v) (e : U x v) : v = a ∨ v = p ∨ v = q := by
    rcases cut x hx v e with hv | att
    · have := induced x hx v hv e
      have := ord.lt v hv
      apply Or.inl
      apply ord.inj _ hv _ ha
      unfold k at atA
      split at atA <;> omega
    exact .inr att
  constructor
  · by_contra absent
    refine small_neighbourhood m path (show a ≠ q from fun h => qx (h ▸ ha))
      ax (fun h => qx (h.symm ▸ hx)) ?_
    exact fun y e => (only y e).imp_right fun h => h.resolve_left (fun yp => absent (yp ▸ e))
  by_contra absent
  refine small_neighbourhood m path (show a ≠ p from fun h => px (h ▸ ha))
    ax (fun h => px (h.symm ▸ hx)) ?_
  exact fun y e => (only y e).imp_right fun h => h.resolve_right (fun yq => absent (yq ▸ e))

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset
variable {V : Type*} [Fintype V]

/-- The orientation spectrum is the full interval whenever deleting
two vertices leaves an induced path as a component. Its order can
be any positive integer. Edges from the path to p or q are arbitrary. -/
theorem traceable_path_component_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  by_cases small : X.card ≤ 2
  · exact traceable_small_cut_spectrum U sym loopless path X p q pq px qx ne small cut t
  have size : 2 ≤ Fintype.card V := (card_pair pq).symm.trans_le (card_le_univ _)
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases eq_or_lt_of_le hi with rfl | lt
  · exact basic.2.2.1
  by_cases low : t ≤ 4
  · have bound : cap U univ ≤ Fintype.card V := by simpa using Pair.capacity_le_card U univ
    exact traceable_through_four U sym loopless path t lo (le_min low (hi.trans bound))
  by_contra missing
  have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt, missing⟩
  have ends {x : V} := Pair.endpoint_contacts (x := x) m path px qx (by omega) cut ord induced
  have first (z : V) (hz : z ∈ X) (zero : s z = 0) : U z p ∧ U z q :=
    ends hz (.inl zero)
  by_cases outside : 3 ≤ (univ \ X).card
  · obtain ⟨_, span, gap, inside⟩ := Pair.place_middle sym path pq px qx cut ord
      (fun z hz h => (sym _ _).mp (first z hz h).1) (fun _ hz h => (ends hz (.inr h)).2) ne
    rcases le_or_gt t (cap U (univ \ X)) with low | high
    · exact missing (separated_middle U sym loopless span X p q gap inside cut t lo low)
    exact Pair.path_component_outside m ord induced high
      (Pair.middle_outside_p3 m span gap inside cut outside)
  have sub : ({p,q} : Finset V) ⊆ univ \ X := by simp [Finset.insert_subset_iff, px, qx]
  have pair : univ \ X = {p,q} :=
    (eq_of_subset_of_card_le sub (by rw [card_pair pq]; omega)).symm
  exact Pair.path_component_pair m ord induced pq px qx pair first

theorem traceable_path_component_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (ne : X.Nonempty)
    (cut : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    {s : V → ℕ} (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_path_component_spectrum U sym loopless path X p q pq px qx ne cut ord induced
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
