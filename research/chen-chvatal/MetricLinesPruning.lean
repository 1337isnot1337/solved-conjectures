import MetricLinesForks

/-! Using forks to control the degree of nonshort pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

namespace Band
variable {X : Type*} [MetricSpace X] {u v a x y z w : X} {b : Band X} {r : ℕ}
variable {U W : Finset X}

/-- Nonshort neighbours include the vertex itself. -/
def bad (b : Band X) (W : Finset X) (u : X) := keep W fun v => ¬b.Short u v

theorem observation (s : b.Short a u) (t : b.Short a w) (e : line a u = line a w)
    (h : b.Short u x) (k : ¬b.Short w x) (wx : w ≠ x) :
    b.Middle a x ∨ b.Middle w x := by
  by_cases l : b.Long w x
  · left
    have ax : a ≠ x := fun ha => k (ha ▸ t.rev)
    refine ⟨ax, fun g => s.exclude g h ?_, fun g => ?_⟩
    · rw [e, line_symm]
      exact t.rev.includePt l g
    · have hx := s.includePt g h
      rw [e] at hx
      rcases t.cross hx ax.symm wx.symm with hk|hk
      · exact k hk.2
      · exact g.ns hk.1
  · exact .inr ⟨wx, k, l⟩

/-- Two distinct long generators have all four cross distances short. -/
theorem long_cross (l : b.Long u v) (k : b.Long x y)
    (e : line u v = line x y) (hx : x ≠ u) (hy : y ≠ u) :
    b.Short u x ∧ b.Short u y ∧ b.Short v x ∧ b.Short v y := by
  obtain ⟨a, c⟩ := k.cross (e ▸ left_mem u v) hx.symm hy.symm
  have xv : x ≠ v := fun h => l.ns (h ▸ a.rev)
  have yv : y ≠ v := fun h => l.ns (h ▸ c.rev)
  exact ⟨a.rev, c.rev, (l.cross (e.symm ▸ left_mem x y) hx xv).2,
    (l.cross (e.symm ▸ right_mem x y) hy yv).2⟩

/-- An endpoint separated by a long edge cannot be short to both generators. -/
theorem separate (l : b.Long u v) (k : b.Long x y) (e : line u v = line x y)
    (h : b.Long u w) (ne : w ≠ v) : ¬b.Short w x ∨ ¬b.Short w y := by
  by_cases hw : b.Short w x
  · right
    intro g
    have m := k.includePt hw.rev g.rev
    rw [← e] at m
    exact h.ns (l.cross m h.ne.symm ne).1
  · exact .inl hw

/-- A long edge whose second endpoint can be avoided by a fork at the first. -/
def charged (b : Band X) (U : Finset X) (u v : X) :=
  b.Long u v ∧ ∃ w, b.Fork U u w ∧ w ≠ v

def lowMiddle (b : Band X) (U : Finset X) (r : ℕ) : Prop :=
  ∀ a ∈ U, #(keep U (b.Middle a)) ≤ r

theorem charged_hit (small : b.lowMiddle U r) (h : b.charged U u v) :
    ∃ T : Finset X, #T ≤ 2 * r + 1 ∧
    ∀ x ∈ U, ∀ y ∈ U, b.Long x y → line u v = line x y → x ∈ T ∨ y ∈ T := by
  obtain ⟨l, w, ⟨ne, hw, a, ha, s, t, e⟩, nv⟩ := h
  let T := insert u (keep U (b.Middle a) ∪ keep U (b.Middle w))
  refine ⟨T, ?_, ?_⟩
  · apply (card_insert_le ..).trans
    have hm := (card_union_le ..).trans (Nat.add_le_add (small a ha) (small w hw))
    omega
  intro x hx y hy k f
  by_cases xu : x = u
  · exact .inl (mem_insert.mpr (.inl xu))
  by_cases yu : y = u
  · exact .inr (mem_insert.mpr (.inl yu))
  obtain ⟨sx, sy, _⟩ := long_cross l k f xu yu
  have uw := s.fork t e ne
  have defect : ∀ z ∈ U, b.Short u z → ¬b.Short w z → z ∈ T := by
    intro z hz su sw
    have wz : w ≠ z := fun he => uw.ns (he.symm ▸ su)
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    exact (observation s t e su sw wz).imp (fun m => mem_keep.mpr ⟨hz, m⟩)
      (fun m => mem_keep.mpr ⟨hz, m⟩)
  exact (separate l k f uw nv).imp (defect x hx sx) (defect y hy sy)

variable [Fintype X]

theorem charged_bound (small : b.lowMiddle U r) :
    #(pairs U U (b.charged U)) ≤ #(lines X) * (2 * (2 * r + 1)) := by
  apply line_bound _ (fun _ hp => (mem_pairs.mp hp).2.2.1.ne)
  intro L
  let A := (pairs U U (b.charged U)).filter fun p => line p.1 p.2 = L
  let E := (pairs U U b.Long).filter fun p => line p.1 p.2 = L
  change #A ≤ _
  rcases A.eq_empty_or_nonempty with h|⟨p, hp⟩
  · simp [h]
  obtain ⟨h, e⟩ := mem_filter.mp hp
  obtain ⟨_, _, l⟩ := mem_pairs.mp h
  obtain ⟨T, ht, hit⟩ := charged_hit small l
  have sub : A ⊆ E := by
    intro q hq
    obtain ⟨k, f⟩ := mem_filter.mp hq
    obtain ⟨hx, hy, g⟩ := mem_pairs.mp k
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hx, hy, g.1⟩, f⟩
  have hs : Single E := by
    apply long_single (b := b) (L := L)
    exact fun _ hq => ⟨(mem_pairs.mp (mem_filter.mp hq).1).2.2, (mem_filter.mp hq).2⟩
  apply (card_le_card sub).trans
  apply le_trans _ (show 2 * #T * 1 ≤ 2 * (2 * r + 1) by omega)
  refine hit_bound ?_ (fun x _ => hs.cost x) ?_
  · intro q hq
    obtain ⟨k, f⟩ := mem_filter.mp hq
    obtain ⟨hx, hy, g⟩ := mem_pairs.mp k
    exact hit _ hx _ hy g (e.trans f.symm)
  · intro q hq
    obtain ⟨k, f⟩ := mem_filter.mp hq
    obtain ⟨hx, hy, g⟩ := mem_pairs.mp k
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨hy, hx, g.rev⟩, (line_symm ..).trans f⟩

/-- Keep all original lines when restricting the set of endpoints. -/
theorem prune_forks (small : b.lowMiddle U r) (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    ∃ W ⊆ U, #U ≤ #W + 14 * r^3 ∧ ∀ u ∈ W, #(b.bad W u) ≤ 3 * r^2 := by
  let P := fun u v => b.Middle u v ∨ b.charged U u v
  let F := b.forks U
  have fs : F ⊆ U := keep_sub ..
  have cost : #(pairs F F P) ≤ 8 * r^3 * r^2 := by
    apply (split_card _ (pairs U U b.Middle) (pairs U U (b.charged U)) ?_).trans
    · apply (Nat.add_le_add (b.middle_bound U) (charged_bound small)).trans
      nlinarith only [hl, Nat.mul_le_mul_right r hl, Nat.pow_le_pow_right hr (show 4 ≤ 5 by decide)]
    · intro p hp
      obtain ⟨hu, hv, h⟩ := mem_pairs.mp hp
      exact h.imp (fun g => mem_pairs.mpr ⟨fs hu, fs hv, g⟩)
        (fun g => mem_pairs.mpr ⟨fs hu, fs hv, g⟩)
  let W := keep F fun u => #(keep F (P u)) ≤ r^2
  have ws : W ⊆ F := keep_sub ..
  have wc : #F ≤ #W + 8 * r^3 := prune (by positivity) cost
  have fc : #U ≤ #F + 6 * r^3 := b.forks_size U hr hl
  refine ⟨W, Subset.trans ws fs, by omega, ?_⟩
  intro u hu
  obtain ⟨fu, c⟩ := mem_keep.mp hu
  obtain ⟨_, w, fw⟩ := mem_keep.mp fu
  apply (split_card _ (keep F (P u)) {u, w} ?_).trans
  · have k := pair_le u w
    have j := Nat.one_le_pow 2 r hr
    omega
  intro v hv
  obtain ⟨vw, ns⟩ := mem_keep.mp hv
  by_cases e : v = u ∨ v = w
  · exact .inr (by simpa using e)
  left
  apply mem_keep.mpr
  refine ⟨ws vw, ?_⟩
  by_cases l : b.Long u v
  · exact .inr ⟨l, w, fw, fun h => e (.inr h.symm)⟩
  · exact .inl ⟨fun h => e (.inl h.symm), ns, l⟩

theorem prepare (b : Band X) (hr : 0 < r) (hl : #(lines X) ≤ r^4) :
    ∃ W : Finset X, Fintype.card X ≤ #W + 16 * r^3 ∧ b.lowMiddle W r ∧
      ∀ u ∈ W, #(b.bad W u) ≤ 3 * r^2 := by
  let U := keep univ fun u => #(keep univ (b.Middle u)) ≤ r
  have hu : Fintype.card X ≤ #U + 2 * r^3 := by
    rw [← card_univ]
    exact prune hr ((b.middle_bound univ).trans (by nlinarith))
  have sub : ∀ V : Finset X, V ⊆ U → b.lowMiddle V r := by
    intro V hv a ha
    apply le_trans _ (mem_keep.mp (hv ha)).2
    exact card_le_card fun _ h => mem_keep.mpr ⟨mem_univ _, (mem_keep.mp h).2⟩
  obtain ⟨W, hw, hc, hb⟩ := prune_forks (sub U (Finset.Subset.refl _)) hr hl
  exact ⟨W, by omega, sub W hw, hb⟩

end Band
end MetricLines
