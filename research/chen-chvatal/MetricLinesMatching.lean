import MetricLinesCounting

/-! Same-line matchings. Adapted from Chiniforooshan and Chvátal, Theorem 3. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines
variable {X : Type*} [MetricSpace X] {u v a x y z w : X} {b : Band X} {r : ℕ}

/-- A uniform edge type within one matching. -/
def same (b : Band X) (t : Bool) (u v : X) : Prop :=
  if t then b.Short u v else b.Long u v

variable {t : Bool}

theorem same.ne (h : same b t u v) : u ≠ v := by
  cases t
  · exact Band.Long.ne h
  · exact Band.Short.ne h

theorem same.cross (h : same b t x y) (hu : u ∈ line x y) (hx : u ≠ x) (hy : u ≠ y) :
    ∃ z, (z = x ∨ z = y) ∧ same b (!t) u z := by
  cases t
  · exact ⟨x, .inl rfl, (Band.Long.cross h hu hx hy).1.rev⟩
  · rcases Band.Short.cross h hu hx hy with p|p
    · exact ⟨x, .inl rfl, p.1.rev⟩
    · exact ⟨y, .inr rfl, p.2.rev⟩

/-- A cross line cannot contain a third generator disjoint from its defining pair. -/
theorem same.separate (h : same b t x y) (c : same b (!t) u z)
    (hu : u ∈ line x y) (hz : z ∈ line x y)
    (ux : u ≠ x) (uy : u ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (hx : x ∈ line u z) (hy : y ∈ line u z) : False := by
  cases t
  · exact Band.Short.exclude c (Band.Long.cross h hu ux uy).1.rev
      (Band.Long.cross h hz zx zy).1.rev hx
  · exact Band.Short.exclude h (Band.Long.cross c hx ux.symm zx.symm).1.rev
      (Band.Long.cross c hy uy.symm zy.symm).1.rev hu

/-- Both endpoints of an ordered generator. -/
def ends (p : X × X) : Finset X := {p.1, p.2}

omit [MetricSpace X] in
theorem Single.other {E : Finset (X × X)} (h : Single E)
    (rev : ∀ p ∈ E, p.swap ∈ E) (p : X × X) (hp : p ∈ E)
    (q : X × X) (hq : q ∈ E) (hx : q.1 ∉ ends p) (a : X) (ha : a ∈ ends p) :
    a ≠ q.1 ∧ a ≠ q.2 := by
  constructor
  · exact fun e => hx (e ▸ ha)
  · intro e
    apply hx
    rcases mem_insert.mp ha with u|u
    · exact mem_insert.mpr (.inr (mem_singleton.mpr
        (h _ (rev q hq) p hp (e.symm.trans u))))
    · exact mem_insert.mpr (.inl
        (h _ (rev q hq) _ (rev p hp) (e.symm.trans (mem_singleton.mp u))))

/-- Generators contained in full in a given set of points. -/
def trace (E : Finset (X × X)) (L : Set X) :=
  E.filter fun p => p.1 ∈ L ∧ p.2 ∈ L

variable [Fintype X]

theorem cross_trace {E : Finset (X × X)} (h : Single E)
    (rev : ∀ p ∈ E, p.swap ∈ E) (col : ∀ p ∈ E, same b t p.1 p.2)
    {L : Set X} (eq : ∀ p ∈ E, line p.1 p.2 = L)
    (p : X × X) (hp : p ∈ E) (q : X × X) (hq : q ∈ E) (hne : p.1 ∉ ends q) :
    ∃ K ∈ lines X, #(trace E K) ≤ 4 ∧ p ∈ trace E K ∧ q ∈ trace E K := by
  have pu : p.1 ∈ L := eq p hp ▸ left_mem p.1 p.2
  have hq₁ : p.1 ≠ q.1 := fun e => hne (mem_insert.mpr (.inl e))
  have hq₂ : p.1 ≠ q.2 := fun e => hne (mem_insert.mpr (.inr (mem_singleton.mpr e)))
  have hu : p.1 ∈ line q.1 q.2 := (eq q hq).symm ▸ pu
  obtain ⟨z, hz, c⟩ := (col q hq).cross hu hq₁ hq₂
  have hzm : z ∈ ends q := by simpa [ends] using hz
  have zl : z ∈ L := by
    rw [← eq q hq]
    rcases hz with rfl|rfl
    · exact left_mem _ _
    · exact right_mem _ _
  refine ⟨line p.1 z, line_mem c.ne, ?_, mem_filter.mpr
    ⟨hp, left_mem _ _, rotate ((eq p hp).symm ▸ zl)⟩, mem_filter.mpr ⟨hq, ?_⟩⟩
  · apply le_trans _ (quad_le p.1 p.2 q.1 q.2)
    apply h.bound (filter_subset _ _)
    intro g hg
    obtain ⟨hg', hx, hy⟩ := mem_filter.mp hg
    by_contra hn
    have gp : g.1 ∉ ends p := by simp [ends] at *; tauto
    have gq : g.1 ∉ ends q := by simp [ends] at *; tauto
    obtain ⟨ux, uy⟩ := h.other rev p hp g hg' gp p.1 (mem_insert_self ..)
    obtain ⟨zx, zy⟩ := h.other rev q hq g hg' gq z hzm
    exact (col g hg').separate c ((eq g hg').symm ▸ pu) ((eq g hg').symm ▸ zl)
      ux uy zx zy hx hy
  · rw [line_symm]
    rcases hz with rfl|rfl
    · exact ⟨left_mem .., rotate hu⟩
    · exact ⟨rotate (show p.1 ∈ line q.2 q.1 by rw [line_symm]; exact hu), left_mem ..⟩

/-- Count ordered pairs of generators. There are at most two intersecting
choices per generator and at most sixteen disjoint choices per cross line. -/
theorem matching_bound {E : Finset (X × X)} (h : Single E)
    (rev : ∀ p ∈ E, p.swap ∈ E) (col : ∀ p ∈ E, same b t p.1 p.2)
    {L : Set X} (eq : ∀ p ∈ E, line p.1 p.2 = L)
    (hr : 0 < r) (hl : #(lines X) ≤ r^4) : #E ≤ 6 * r^2 := by
  let A := pairs E E (fun p q => q.1 ∈ ends p)
  let B := pairs E E (fun p q => q.1 ∉ ends p)
  have ha : #A ≤ #E * 2 := by
    apply row_bound
    intro p _
    apply le_trans _ (pair_le p.1 p.2)
    exact h.bound (keep_sub _ _) _ (fun _ hg => (mem_keep.mp hg).2)
  have hb : #B ≤ #(lines X) * 16 := by
    apply via B (lines X) (fun K g =>
      #(trace E K) ≤ 4 ∧ g.1 ∈ trace E K ∧ g.2 ∈ trace E K)
    · intro g hg
      obtain ⟨hp, hq, hne⟩ := mem_pairs.mp hg
      obtain ⟨K, hK, u, v, w⟩ := cross_trace h rev col eq _ hq _ hp hne
      exact ⟨K, hK, u, w, v⟩
    · intro K _
      by_cases hk : #(trace E K) ≤ 4
      · apply le_trans _ (show #(trace E K ×ˢ trace E K) ≤ 16 by
          rw [card_product]; exact Nat.mul_le_mul hk hk)
        exact card_le_card fun _ hg => mem_product.mpr (mem_keep.mp hg).2.2
      · simp [keep, hk]
  have hm : #(E ×ˢ E) ≤ #A + #B := by
    apply split_card
    intro g hg
    have u := mem_product.mp hg
    by_cases e : g.2.1 ∈ ends g.1
    · exact .inl (mem_pairs.mpr ⟨u.1, u.2, e⟩)
    · exact .inr (mem_pairs.mpr ⟨u.1, u.2, e⟩)
  rw [card_product] at hm
  by_contra! he
  have h₁ : 1 ≤ r^2 := Nat.one_le_pow _ _ hr
  nlinarith [Nat.mul_le_mul_right (#E) he.le, Nat.mul_le_mul_right (r^2) he.le,
    Nat.mul_le_mul_right (#E) h₁]

end MetricLines
