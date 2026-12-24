import MetricLinesMatching

/-! Pruning by middle degree and counting the points outside all forks. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

namespace Band
variable {X : Type*} [MetricSpace X] {u v a x y z w : X} {b : Band X} {r : ℕ}
variable {U W : Finset X}

/-- The end of a pair of short generators with common centre. -/
def Fork (b : Band X) (U : Finset X) (u w : X) : Prop :=
  u ≠ w ∧ w ∈ U ∧ ∃ a ∈ U, b.Short a u ∧ b.Short a w ∧ line a u = line a w

def forks (b : Band X) (U : Finset X) := keep U fun u => ∃ w, b.Fork U u w

theorem long_single {E : Finset (X × X)} {L : Set X}
    (h : ∀ p ∈ E, b.Long p.1 p.2 ∧ line p.1 p.2 = L) : Single E := by
  intro p hp q hq eq
  obtain ⟨l, e⟩ := h p hp
  obtain ⟨l', e'⟩ := h q hq
  rw [eq] at l e
  exact l.unique l' (e.trans e'.symm)

omit [MetricSpace X] in
/-- A same-line class with at most one underlying unordered pair. -/
theorem orientations {E : Finset (X × X)} (hne : ∀ p ∈ E, p.1 ≠ p.2)
    (h : ∀ p ∈ E, ∀ q ∈ E, (q.1 = p.1 ∨ q.1 = p.2) ∧ (q.2 = p.1 ∨ q.2 = p.2)) : #E ≤ 2 := by
  rcases E.eq_empty_or_nonempty with he|⟨p, hp⟩
  · simp [he]
  have hs : Single E := by
    intro i hi j hj he
    rcases (h i hi j hj).2 with hji|hji
    · exact (hne j hj (he.symm.trans hji.symm)).elim
    · exact hji.symm
  apply le_trans _ (pair_le p.1 p.2)
  exact hs.bound (Finset.Subset.refl _) _ (fun q hq => by simpa using (h p hp q hq).1)

variable [Fintype X]

theorem middle_bound (b : Band X) (U : Finset X) :
    #(pairs U U b.Middle) ≤ #(lines X) * 2 := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.1)
  intro L
  apply orientations (fun _ hp => (mem_pairs.mp (mem_filter.mp hp).1).2.2.1)
  intro p hp q hq
  obtain ⟨h, e⟩ := mem_filter.mp hp
  have he := e.trans (mem_filter.mp hq).2.symm
  exact ⟨(mem_pairs.mp h).2.2.ends (he.symm ▸ left_mem q.1 q.2),
    (mem_pairs.mp h).2.2.ends (he.symm ▸ right_mem q.1 q.2)⟩

theorem long_bound (b : Band X) (U : Finset X)
    (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    #(pairs U U b.Long) ≤ #(lines X) * (6 * r^2) := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.ne)
  intro L
  refine matching_bound (b := b) (t := false) (L := L)
    (long_single (b := b) (L := L) ?_) ?_ ?_ (fun _ h => (mem_filter.mp h).2) hr hl
  · intro p hp
    obtain ⟨h, e⟩ := mem_filter.mp hp
    exact ⟨(mem_pairs.mp h).2.2, e⟩
  · intro p hp
    obtain ⟨h, e⟩ := mem_filter.mp hp
    obtain ⟨hu, hv, l⟩ := mem_pairs.mp h
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hv, hu, l.rev⟩, (line_symm _ _).trans e⟩
  · exact fun _ h => (mem_pairs.mp (mem_filter.mp h).1).2.2

theorem no_fork_bound (b : Band X) (U : Finset X)
    (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    #(pairs (U \ b.forks U) (U \ b.forks U) b.Short) ≤ #(lines X) * (6 * r^2) := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.ne)
  intro L
  refine matching_bound (b := b) (t := true) (L := L) ?_ ?_ ?_
    (fun _ h => (mem_filter.mp h).2) hr hl
  · intro p hp q hq he
    obtain ⟨h, e⟩ := mem_filter.mp hp
    obtain ⟨k, f⟩ := mem_filter.mp hq
    obtain ⟨hu, hv, s⟩ := mem_pairs.mp h
    obtain ⟨_, hw, t⟩ := mem_pairs.mp k
    rw [← he] at t f
    by_contra hn
    exact (mem_sdiff.mp hv).2 (mem_keep.mpr ⟨(mem_sdiff.mp hv).1, q.2, hn,
      (mem_sdiff.mp hw).1, p.1, (mem_sdiff.mp hu).1, s, t, e.trans f.symm⟩)
  · intro p hp
    obtain ⟨h, e⟩ := mem_filter.mp hp
    obtain ⟨hu, hv, s⟩ := mem_pairs.mp h
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hv, hu, s.rev⟩, (line_symm _ _).trans e⟩
  · exact fun _ h => (mem_pairs.mp (mem_filter.mp h).1).2.2

/-- Outside the fork endpoints both colours give matchings on each line. -/
theorem forks_size (b : Band X) (U : Finset X)
    (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    #U ≤ #(b.forks U) + 6 * r^3 := by
  let H := U \ b.forks U
  have hd : #(pairs H H Eq) ≤ #H * 1 := by
    apply row_bound
    intro a _
    exact card_le_one.mpr fun _ h _ k => (mem_keep.mp h).2.symm.trans (mem_keep.mp k).2
  have hall : #(H ×ˢ H) ≤ #(pairs H H Eq ∪ pairs H H b.Middle) +
      #(pairs H H b.Short ∪ pairs H H b.Long) := by
    apply split_card
    intro p hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    by_cases e : p.1 = p.2
    · exact .inl (mem_union.mpr (.inl (mem_pairs.mpr ⟨hu, hv, e⟩)))
    by_cases s : b.Short p.1 p.2
    · exact .inr (mem_union.mpr (.inl (mem_pairs.mpr ⟨hu, hv, s⟩)))
    by_cases l : b.Long p.1 p.2
    · exact .inr (mem_union.mpr (.inr (mem_pairs.mpr ⟨hu, hv, l⟩)))
    exact .inl (mem_union.mpr (.inr (mem_pairs.mpr ⟨hu, hv, e, s, l⟩)))
  rw [card_product] at hall
  have hs : #H * #H ≤ #H * 1 + #(lines X) * 2 + (#(lines X) * (6 * r^2) + #(lines X) * (6 * r^2)) :=
    hall.trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hd (b.middle_bound H)))
      ((card_union_le ..).trans (Nat.add_le_add (b.no_fork_bound U hr hl) (b.long_bound H hr hl))))
  have h : #H ≤ 6 * r^3 := by
    by_contra! he
    have k : 1 ≤ r^3 := Nat.one_le_pow _ _ hr
    nlinarith only [hs, hl, Nat.mul_le_mul_right (6 * r^2) hl, Nat.pow_le_pow_right hr (show 4 ≤ 6 by decide),
      Nat.mul_le_mul_right (#H) he.le, Nat.mul_le_mul_right (r^3) he.le,
      Nat.mul_le_mul_right (#H) k, he, k]
  have hk : #H + #(b.forks U) = #U := card_sdiff_add_card_eq_card (keep_sub ..)
  omega

end Band
end MetricLines
