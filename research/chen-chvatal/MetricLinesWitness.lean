import MetricLinesPruning

/-! A certificate for surviving short edges from repeated long generators. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

namespace Band
variable {X : Type*} [MetricSpace X] {u v a x y z w : X} {b : Band X} {r : ℕ}
variable {U W : Finset X}

/-- No second underlying long pair on this line inside W. -/
def Rare (b : Band X) (W : Finset X) (u v : X) : Prop :=
  b.Long u v ∧ ∀ x ∈ W, ∀ y ∈ W, b.Long x y → line u v = line x y → x = u ∨ x = v

theorem rare_bound [Fintype X] (b : Band X) (W : Finset X) :
    #(pairs W W (b.Rare W)) ≤ #(lines X) * 2 := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.1.ne)
  intro L
  apply orientations (fun _ hp => (mem_pairs.mp (mem_filter.mp hp).1).2.2.1.ne)
  intro p hp q hq
  obtain ⟨h, e⟩ := mem_filter.mp hp
  obtain ⟨k, f⟩ := mem_filter.mp hq
  obtain ⟨hx, hy, l, _⟩ := mem_pairs.mp k
  have m := (mem_pairs.mp h).2.2.2
  exact ⟨m _ hx _ hy l (e.trans f.symm), m _ hy _ hx l.rev (e.trans
    ((line_symm _ _).trans f).symm)⟩

/-- Each long neighbour outside K can be distinguished by a point
whose entire set of nonshort neighbours is contained in D. -/
def Detects (b : Band X) (W : Finset X) (u : X) (K D : Finset X) : Prop :=
  ∀ z ∈ W, b.Long u z → z ∉ K → ∃ x, b.Short u x ∧ b.Long z x ∧ b.bad W x ⊆ D

/-- Choose the two exceptional sets before the opposite endpoint is specified. -/
theorem certificate (small : b.lowMiddle W r)
    (deg : ∀ x ∈ W, #(b.bad W x) ≤ 3 * r^2) (hr : 0 < r)
    (h : #(keep W (b.Rare W u)) ≤ r) :
    ∃ K D : Finset X, #K ≤ 3 * r ∧ #D ≤ 6 * r^2 ∧ D ⊆ W ∧ b.Detects W u K D := by
  by_cases rep : ∃ v ∈ W, b.Long u v ∧ ¬ b.Rare W u v
  · obtain ⟨v, _, l, hn⟩ := rep
    unfold Rare at hn
    have h' := not_and.mp hn l
    push Not at h'
    obtain ⟨x, hx, y, hy, k, e, xu, xv⟩ := h'
    have yu : y ≠ u := by
      intro ey
      subst y
      exact xv (k.rev.unique l ((line_symm ..).trans e.symm))
    obtain ⟨sx, sy, _⟩ := long_cross l k e xu yu
    let K := insert v (keep W (b.Middle x) ∪ keep W (b.Middle y))
    let D := b.bad W x ∪ b.bad W y
    refine ⟨K, D, ?_, ?_, ?_, ?_⟩
    · apply (card_insert_le ..).trans
      have hK := (card_union_le ..).trans (Nat.add_le_add (small x hx) (small y hy))
      omega
    · apply (card_union_le ..).trans
      have hD := Nat.add_le_add (deg x hx) (deg y hy)
      omega
    · exact union_subset (keep_sub ..) (keep_sub ..)
    intro z hz uz nz
    have zv : z ≠ v := fun he => nz (mem_insert.mpr (.inl he))
    have make : ∀ p, b.Short u p → ¬b.Short z p → ¬b.Middle p z → b.Long z p := by
      intro p sp np nm
      by_contra nl
      exact nm (Middle.rev ⟨fun he => uz.ns (he.symm ▸ sp), np, nl⟩)
    rcases separate l k e uz zv with nx|ny
    · have nm : ¬b.Middle x z := fun m =>
        nz (mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_keep.mpr ⟨hz, m⟩)))))
      exact ⟨x, sx, make x sx nx nm, subset_union_left⟩
    · have nm : ¬b.Middle y z := fun m =>
        nz (mem_insert.mpr (.inr (mem_union.mpr (.inr (mem_keep.mpr ⟨hz, m⟩)))))
      exact ⟨y, sy, make y sy ny nm, subset_union_right⟩
  · refine ⟨keep W (b.Rare W u), ∅, by omega, by simp, empty_subset _, ?_⟩
    intro z hz l ne
    exact (rep ⟨z, hz, l, fun k => ne (mem_keep.mpr ⟨hz, k⟩)⟩).elim

/-- An ordered edge must pass the tests from its first endpoint. -/
def Pass (b : Band X) (W : Finset X) (r : ℕ) (u a : X) : Prop :=
  b.Short u a ∧ ∃ K D : Finset X, #K ≤ 3 * r ∧ a ∉ D ∧
    #(b.bad W a ∩ D) ≤ 2 * r ∧ b.Detects W u K D

theorem intersections {D : Finset X} (sub : D ⊆ W)
    (deg : ∀ x ∈ W, #(b.bad W x) ≤ 3 * r^2) (hr : 0 < r) (dc : #D ≤ 6 * r^2) :
    #(keep W fun a => 2 * r < #(b.bad W a ∩ D)) ≤ 9 * r^3 := by
  let P := fun a x => ¬b.Short a x
  have pc : #(pairs W D P) ≤ 9 * r^3 * (2 * r) := by
    rw [transpose]
    apply le_trans (b := #D * (3 * r^2))
    · apply row_bound
      intro x hx
      apply le_trans _ (deg x (sub hx))
      apply card_le_card
      intro a ha
      exact mem_keep.mpr ⟨(mem_keep.mp ha).1, fun sa => (mem_keep.mp ha).2 sa.rev⟩
    · apply (Nat.mul_le_mul_right _ dc).trans
      exact le_of_eq (by ring)
  have eq : ∀ a, b.bad W a ∩ D = keep D (P a) := by
    intro a
    ext x
    simp only [bad, mem_inter, mem_keep, P]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  simp_rw [eq]
  have ht := prune (by positivity) pc
  have he := card_filter_add_card_filter_not (s := W)
    (fun a => #(keep D (P a)) ≤ 2 * r)
  have eq₁ : keep W (fun a => #(keep D (P a)) ≤ 2 * r) =
      W.filter (fun a => #(keep D (P a)) ≤ 2 * r) := by ext; simp
  have eq₂ : keep W (fun a => 2 * r < #(keep D (P a))) =
      W.filter (fun a => ¬ #(keep D (P a)) ≤ 2 * r) := by ext; simp
  rw [eq₁] at ht
  rw [eq₂]
  omega

theorem rejected {A : Finset X} (sub : A ⊆ W) (small : b.lowMiddle W r)
    (deg : ∀ x ∈ W, #(b.bad W x) ≤ 3 * r^2) (hr : 0 < r)
    (hu : u ∈ A) (h : #(keep W (b.Rare W u)) ≤ r) :
    #(keep A fun a => ¬ b.Pass W r u a) ≤ 18 * r^3 := by
  obtain ⟨K, D, hk, hd, dw, det⟩ := certificate small deg hr h
  have bound := intersections dw deg hr hd
  apply (split_card _ (b.bad W u ∪ D) (keep W fun a => 2 * r < #(b.bad W a ∩ D)) ?_).trans
  · have cost := (card_union_le ..).trans (Nat.add_le_add (deg u (sub hu)) hd)
    have he := Nat.pow_le_pow_right hr (show 2 ≤ 3 by decide)
    omega
  intro a ha
  obtain ⟨ha', np⟩ := mem_keep.mp ha
  have aw := sub ha'
  by_cases s : b.Short u a
  · by_cases ad : a ∈ D
    · exact .inl (mem_union.mpr (.inr ad))
    right
    exact mem_keep.mpr ⟨aw, lt_of_not_ge (fun hle => np ⟨s, K, D, hk, ad, hle, det⟩)⟩
  · exact .inl (mem_union.mpr (.inl (mem_keep.mpr ⟨aw, s⟩)))

end Band
end MetricLines
