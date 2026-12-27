import GPComponentClique
import GPMiddleProfileCore

/-!
# Choosing a suffix of the separated middle block

Delete the left attachment and then initial segments of the block.
As the remaining capacity crosses the target, the block still has a
nonempty suffix. The deleted vertices, including the left
attachment, form the required exterior path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X W : Finset V} {p q : V} {r s : V → ℕ} {t : ℕ}

/-- A nonempty side of a two-vertex cut in a missing-score graph
contains an induced three-vertex path. Otherwise the closed
neighbourhood of any one of its vertices is a clique component. -/
theorem boundary_p3 (m : MissingDegree U t) (path : HasPath U univ)
    (cut : Gap.Boundary U W p q) (ne : W.Nonempty) : ContainsP3 U W := by
  classical
  by_contra none
  obtain ⟨a, ha⟩ := ne
  let C := W.filter fun v => v = a ∨ U a v
  have sub : C ⊆ W := filter_subset _ _
  have stay (v) (hv : v ∈ C) (w) (hw : w ∈ W) (e : U v w) : w ∈ C := by
    refine mem_filter.mpr ⟨hw, ?_⟩
    rcases (mem_filter.mp hv).2 with rfl | av
    · exact .inr e
    by_contra! out
    exact none ⟨a, ha, v, sub hv, w, hw, av, e, out.1.symm, out.2⟩
  have cl : Clique U C := by
    intro v hv w hw ne
    rcases (mem_filter.mp hv).2 with rfl | av
    · exact ((mem_filter.mp hw).2.resolve_left ne.symm)
    rcases (mem_filter.mp hw).2 with rfl | aw
    · exact (m.sym _ _).mp av
    exact by_contra fun miss =>
      none ⟨v, sub hv, a, ha, w, sub hw, (m.sym _ _).mp av, aw, ne, miss⟩
  have adj (v) (hv : v ∈ C) (w) (e : U v w) : w ∈ C ∨ w = p ∨ w = q :=
    (cut.adj _ (sub hv) _ e).imp_left fun hw => stay v hv w hw e
  exact m.miss ((traceable_clique_component_spectrum U m.sym m.loopless path C p q cut.pq
    (fun h => cut.px (sub h)) (fun h => cut.qx (sub h))
    ⟨a, mem_filter.mpr ⟨ha, .inl rfl⟩⟩ adj cl t).mpr ⟨(by decide : 2 ≤ 5).trans m.low, m.high.le⟩)

/-- After deleting p, the capacity is still at least the target.
After also deleting X, it is strictly smaller. -/
private theorem prefix_crossing (m : MissingDegree U t) (ord : PathOrder U X s)
    (hi : cap U (univ \ X) < t) (p : V) :
    ∃ j < X.card, t = cap U (univ.erase p \ before X s j) := by
  classical
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  let H (k : ℕ) := univ.erase p \ before X s k
  have high : t ≤ cap U (H 0) := by
    have small : univ \ univ.erase p ⊆ {p} := by intro y hy; simpa using hy
    have bound := cap_growth U D o _ _ (erase_subset p univ)
    have := (card_le_card small).trans_eq (card_singleton p)
    have := m.high
    simpa [H, before] using (show t ≤ cap U (univ.erase p) by omega)
  have low : cap U (H X.card) < t := by
    have sub : H X.card ⊆ univ \ X := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨h, ord.lt v h⟩)⟩
    obtain ⟨_, E, st, oe, tr, eq⟩ := cap_attained U D o (H X.card)
    exact eq.symm.trans_lt ((trans_bound oe (st.trans sub) tr).trans_lt hi)
  have ex : ∃ k, cap U (H k) < t := ⟨X.card, low⟩
  have lim := Nat.find_min' ex low
  have lt := Nat.find_spec ex
  obtain ⟨j, jn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro h
    rw [h] at lt
    exact high.not_gt lt)
  rw [jn] at lim lt
  change cap U (H (j+1)) < t at lt
  have ge := Nat.le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
  obtain ⟨x, hx, pos⟩ := ord.onto j lim
  have eq : H (j+1) = (H j).erase x := by
    unfold H
    rw [← Gap.advance ord hx pos]
    ext y
    simp only [mem_erase, mem_sdiff, mem_insert]
    tauto
  have sub : H (j+1) ⊆ H j := eq ▸ erase_subset _ _
  have few : H j \ H (j+1) ⊆ {x} := by
    rw [eq]
    intro v hv
    obtain ⟨a, b⟩ := mem_sdiff.mp hv
    exact mem_singleton.mpr (by_contra fun ne => b (mem_erase.mpr ⟨ne,a⟩))
  have := cap_growth U D o _ _ sub
  have := (card_le_card few).trans_eq (card_singleton x)
  exact ⟨j, lim, show t = cap U (H j) by omega⟩

/-- A suffix of X gives exactly the required terminal capacity.
The remaining vertices form a path starting at p. -/
theorem dual_crossing (m : MissingDegree U t) (ord : PathOrder U univ r)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (eq : W = ((univ \ X).erase p).erase q) (hi : cap U (univ \ X) < t) :
    ∃ (s : V → ℕ) (B : Finset V), PathOrder U X s ∧ B ⊆ X ∧
      (∀ x ∈ X, x ∈ B ↔ X.card - B.card ≤ s x) ∧
      HasPath U B ∧ (∃ b ∈ B, U b q) ∧
      HasPath U (univ \ insert q (W ∪ B)) ∧ t = cap U (insert q (W ∪ B)) := by
  have lt : r q < Fintype.card V := by simpa using ord.lt q (mem_univ _)
  let s (z : V) := r z - (r p + 1)
  have path : PathOrder U X s :=
    middle_order ord X _ _ pq.le lt.le (fun z => by rw [inside]; omega)
  obtain ⟨j, jx, size⟩ := prefix_crossing m path hi p
  let B := X \ before X s j
  obtain ⟨card, part, _⟩ := path_parts path jx.le
  have suffix (x) (hx : x ∈ X) : x ∈ B ↔ X.card - B.card ≤ s x := by
    simp only [B, mem_sdiff, before, mem_filter, hx, true_and]
    change (¬ s x < j) ↔ X.card - (X \ before X s j).card ≤ s x
    rw [card]
    omega
  have terminal : insert q (W ∪ B) = univ.erase p \ before X s j := by
    have nq : q ∉ X := fun h => lt_irrefl _ ((inside q).mp h).2
    have np : p ∉ X := fun h => lt_irrefl _ ((inside p).mp h).1
    have ne : q ≠ p := by rintro rfl; omega
    ext z
    simp only [eq, B, mem_insert, mem_union, mem_erase, mem_sdiff, mem_univ, true_and, before,
      mem_filter]
    grind
  refine ⟨s, B, path, sdiff_subset, suffix, ⟨_, part⟩, ?_, ?_, size.trans (congrArg _ terminal.symm)⟩
  · obtain ⟨b, hb, pos⟩ := ord.onto (r q - 1) (by rw [card_univ]; omega)
    have bx := (inside b).mpr (by omega)
    have last : j ≤ s b := by
      obtain ⟨y, hy, sy⟩ := path.onto j jx
      have := (inside y).mp hy
      unfold s at sy ⊢
      omega
    exact ⟨b, mem_sdiff.mpr ⟨bx, fun h => last.not_gt (mem_filter.mp h).2⟩,
      ord.next _ hb _ (mem_univ _) (by omega)⟩
  rw [terminal]
  obtain ⟨y, hy, sy⟩ := path.onto j jx
  have := (inside y).mp hy
  unfold s at sy
  refine ⟨_, middle_order ord _ (r p) (r y) (by omega) (by omega) ?_⟩
  intro z
  have zp : z = p ↔ r z = r p :=
    ⟨fun h => by rw [h], ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  simp only [mem_sdiff, mem_univ, true_and, and_true, mem_erase, ne_eq, zp, before, mem_filter, inside, s]
  omega

end GPInterval.Rank.Pair
