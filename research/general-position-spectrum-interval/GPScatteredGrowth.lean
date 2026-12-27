import GPScatteredDefs

/-!
# Growing the part adjacent to the second attachment

Read M in reverse, starting next to q. Keep I, q and B and add the first
j vertices of this reversed path. At the target capacity, the absence of
the target score forces the part opposite B to consist of cliques.
If q contributes one extra unit, the same holds after adjoining q.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {M I B R : Finset V}
  {p q : V} {t j : ℕ} {r s : V → ℕ}

private theorem grow_one (o : Orients U D) (S : Finset V) (v : V) :
    cap U (insert v S) ≤ cap U S + 1 := by
  have small : insert v S \ S ⊆ {v} :=
    fun _ h => mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp h).1).resolve_right
      (mem_sdiff.mp h).2)
  exact (cap_growth U D o _ _ (subset_insert _ _)).trans
    (Nat.add_le_add_left ((card_le_card small).trans_eq (card_singleton v)) _)

private theorem suffix_level (o : Orients U D) (ord : PathOrder U M s)
    (high : cap U I + cap U B < t)
    (total : t ≤ cap U (insert q ((I ∪ M) ∪ B))) :
    ∃ j ≤ M.card, t = cap U (insert q ((I ∪ before M s j) ∪ B)) := by
  classical
  let H (j : ℕ) := insert q ((I ∪ before M s j) ∪ B)
  have full : before M s M.card = M := by
    ext v
    exact ⟨fun hv => (mem_filter.mp hv).1, fun hv => mem_filter.mpr ⟨hv, ord.lt v hv⟩⟩
  have top : t ≤ cap U (H M.card) := by unfold H; rwa [full]
  have low : cap U (H 0) ≤ t := by
    have step := grow_one o (I ∪ B) q
    have := capacity_sum o I B
    simpa [H, before] using (show cap U (insert q (I ∪ B)) ≤ t by omega)
  have ex : ∃ j, t ≤ cap U (H j) := ⟨_,top⟩
  have le := Nat.find_min' ex top
  refine ⟨Nat.find ex, le, le_antisymm (Nat.find_spec ex) ?_⟩
  change cap U (H (Nat.find ex)) ≤ t
  by_cases zero : Nat.find ex = 0
  · rwa [zero]
  obtain ⟨k, eq⟩ := Nat.exists_eq_succ_of_ne_zero zero
  rw [eq, Nat.succ_eq_add_one] at le ⊢
  have prev : cap U (H k) < t :=
    lt_of_not_ge (Nat.find_min ex (show k < Nat.find ex by omega))
  obtain ⟨x, hx, sx⟩ := ord.onto k le
  have up : H (k+1) = insert x (H k) := by
    unfold H
    rw [← Gap.advance ord hx sx]
    ext v
    simp only [mem_insert, mem_union]
    tauto
  rw [up]
  exact (grow_one o _ _).trans prev

variable [Fintype V]

private theorem force_clusters (m : MissingDegree U t)
    (dis : Disjoint R B) (sep : ∀ x ∈ R, ∀ y ∈ B, ¬ U x y)
    (qr : q ∉ R) (qb : q ∉ B) (p3 : ContainsP3 U B)
    (outside : HasPath U (univ \ insert q (R ∪ B)))
    (level : t = cap U (insert q (R ∪ B))) :
    ¬ ContainsP3 U R ∧
    (t = cap U B + R.card ∨
      t = cap U B + R.card + 1 ∧ ¬ ContainsP3 U (insert q R)) := by
  obtain ⟨D, o, _, step⟩ := key_order m.sym m.loopless (fun _ => 0)
  have good : ¬ ContainsP3 U R := by
    intro left
    obtain ⟨S, sub, ⟨_, oe, tr, _⟩, card⟩ := anchored_max o q (insert q (R ∪ B))
    have bound := card.symm.trans_le (trans_bound oe sub tr)
    exact m.miss (dual_score m.sym m.loopless dis sep qr qb left p3 outside
      (bound.trans_eq level.symm) level.le)
  refine ⟨good, ?_⟩
  have tr : TransitiveOn D R := by
    intro a ha b hb c hc ab bc
    obtain ⟨ne, direct⟩ := step a b c ab bc
    exact direct (by_contra fun no => good
      ⟨a, ha, b, hb, c, hc, (o _ _).1 ab, (o _ _).1 bc, ne, no⟩)
  have base := anticomplete_cap m.sym o dis sep
  obtain ⟨S, E, sub, oe, trans, size⟩ := cap_attained U D o (R ∪ B)
  have hi := grow_one o (R ∪ B) q
  have lo := trans_bound oe (sub.trans (subset_insert q _)) trans
  have full := (capacity_le_card U R).antisymm (trans_bound o (Subset.refl _) tr)
  by_cases eq : t = cap U B + R.card
  · exact .inl eq
  refine .inr ⟨by omega, ?_⟩
  intro extra
  have dis' : Disjoint (insert q R) B := by
    exact disjoint_left.mpr fun x hx h => (mem_insert.mp hx).elim
      (fun e => qb (e ▸ h)) (fun g => disjoint_left.mp dis g h)
  have upper := capacity_le_card U (insert q R)
  rw [card_insert_of_notMem qr] at upper
  apply m.miss
  exact dual_mixed m.sym m.loopless dis' extra p3 (by rw [insert_union]; exact outside)
    (by omega) (by rw [insert_union, ← level])

private theorem pos_in_B (sc : Scattered U r I M B p q) (x : V) :
    x ∈ B ↔ r q < r x := by
  rw [sc.snd, mem_front]
  have top : r q < Fintype.card V := by simpa using sc.ord.lt q (mem_univ _)
  have here : r x < Fintype.card V := by simpa using sc.ord.lt x (mem_univ _)
  unfold reverseRank
  omega

/-- At the crossing, the open complement runs from p through the
last unused vertex of the original M. It can be the singleton p. -/
private theorem outer_path (sc : Scattered U r I M B p q)
    (ord : PathOrder U M s) (back : ∀ x ∈ M, s x + r x + 1 = r q)
    (le : j ≤ M.card) :
    HasPath U (univ \ insert q ((I ∪ before M s j) ∪ B)) := by
  have lt (x : V) : r x < Fintype.card V := by simpa using sc.ord.lt x (mem_univ _)
  have top := lt q
  have gap := sc.gap
  have start : r p < r q - j := by
    by_cases small : j = 0
    · omega
    obtain ⟨x, hx, pos⟩ := ord.onto (j-1) (by omega)
    have := (sc.mid _).mp hx
    have := back x hx
    omega
  refine ⟨_, middle_order sc.ord _ (r p) (r q-j) start.le (by omega) ?_⟩
  intro x
  have same : x = q ↔ r x = r q :=
    ⟨congrArg r, sc.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  have trunc : x ∈ before M s j ↔ r p < r x ∧ r x < r q ∧ r q-j ≤ r x := by
    rw [before, mem_filter]
    by_cases hx : x ∈ M
    · have := back x hx
      rw [sc.mid]
      omega
    rw [sc.mid] at hx ⊢
    omega
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, same, mem_union, sc.fst,
    mem_front, pos_in_B sc, trunc]
  omega

/-- A missing target above the capacity sum of the two ends forces
a suffix whose union with I consists of cliques. The bit ε records
the gain from adding q to that union and B. -/
theorem scattered_growth (m : MissingDegree U t) (sc : Scattered U r I M B p q)
    (p3 : ContainsP3 U B) (high : cap U I + cap U B < t)
    (ord : PathOrder U M s) (back : ∀ x ∈ M, s x + r x + 1 = r q) :
    ∃ j ε : ℕ, j ≤ M.card ∧ ¬ ContainsP3 U (I ∪ before M s j) ∧
      (ε = 0 ∨ ε = 1 ∧ ¬ ContainsP3 U (insert q (I ∪ before M s j))) ∧
      t = cap U B + I.card + j + ε := by
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have gap := sc.gap
  have eq (x y : V) : x = y ↔ r x = r y :=
    ⟨congrArg r, sc.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  have inB := pos_in_B sc
  have full : insert q ((I ∪ M) ∪ B) = univ.erase p := by
    ext x
    simp only [mem_insert, mem_union, sc.fst, mem_front, sc.mid, inB, mem_erase,
      mem_univ, and_true, ne_eq, eq]
    omega
  have total : t ≤ cap U (insert q ((I ∪ M) ∪ B)) := by
    have step := grow_one o (univ.erase p) p
    rw [insert_erase (mem_univ p)] at step
    rw [full]
    have := m.high
    omega
  obtain ⟨j, le, level⟩ := suffix_level o ord high total
  let R := I ∪ before M s j
  have sub : R ⊆ I ∪ M := union_subset_union (Subset.refl _) (filter_subset _ _)
  have prior (x : V) (hx : x ∈ R) : r x < r q := by
    have h := sub hx
    rw [mem_union, sc.fst, mem_front, sc.mid] at h
    omega
  have dis : Disjoint R B :=
    disjoint_left.mpr fun x hx hb => (prior x hx).not_ge ((inB x).mp hb).le
  have order := outer_path sc ord back le
  obtain ⟨cluster, extra⟩ := force_clusters m dis
    (fun _ hx => sc.sep _ (sub hx)) (fun h => lt_irrefl _ (prior _ h))
    (fun h => lt_irrefl _ ((inB q).mp h)) p3 order level
  have apart : Disjoint I (before M s j) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [sc.fst, mem_front] at hx
    exact hx.not_ge ((sc.mid x).mp (mem_filter.mp hy).1).1.le
  have num : R.card = I.card + j := by
    unfold R
    rw [card_union_of_disjoint apart]
    have := (path_parts ord le).1
    have := card_sdiff_add_card_eq_card (show before M s j ⊆ M from filter_subset _ _)
    omega
  rcases extra with h | ⟨h, all⟩
  · exact ⟨j, 0, le, cluster, .inl rfl, by omega⟩
  exact ⟨j, 1, le, cluster, .inr ⟨rfl, all⟩, by omega⟩

end GPInterval.Rank.Pair
