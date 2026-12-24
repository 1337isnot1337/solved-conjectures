import MetricLinesBase

/-! Counting ordered incidences, always allowing both orientations. -/
noncomputable section
open Finset
open scoped Classical
namespace MetricLines

variable {α β : Type*} {m n : ℕ}

def keep (s : Finset α) (P : α → Prop) := s.filter P

@[simp] theorem mem_keep {a : α} {s : Finset α} {P : α → Prop} :
    a ∈ keep s P ↔ a ∈ s ∧ P a := mem_filter

theorem keep_sub (s : Finset α) (P : α → Prop) : keep s P ⊆ s := filter_subset ..

/-- Count a family using a cover indexed by a second finite set. -/
theorem via (s : Finset α) (t : Finset β) (R : β → α → Prop)
    (cover : ∀ a ∈ s, ∃ b ∈ t, R b a)
    (cost : ∀ b ∈ t, card (keep s (R b)) ≤ m) : #s ≤ #t * m := by
  apply le_trans _ (card_biUnion_le_card_mul t (fun b => s.filter (R b)) m cost)
  apply card_le_card
  intro a ha
  obtain ⟨b, hb, h⟩ := cover a ha
  exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨ha, h⟩⟩

theorem split_card (s t u : Finset α)
    (h : ∀ a ∈ s, a ∈ t ∨ a ∈ u) : #s ≤ #t + #u :=
  le_trans (card_le_card fun a ha => mem_union.mpr (h a ha)) (card_union_le t u)

theorem pair_le (x y : α) : #({x, y} : Finset α) ≤ 2 :=
  (card_insert_le x {y}).trans (by simp)

theorem quad_le (x y z w : α) : #({x, y, z, w} : Finset α) ≤ 4 := by
  have h := card_insert_le x {y, z, w}
  have k := card_insert_le y {z, w}
  have j := pair_le z w
  omega

def pairs (s : Finset α) (t : Finset β) (R : α → β → Prop) : Finset (α × β) :=
  (s ×ˢ t).filter fun p => R p.1 p.2

@[simp] theorem mem_pairs {s : Finset α} {t : Finset β} {R : α → β → Prop}
    {p : α × β} : p ∈ pairs s t R ↔ p.1 ∈ s ∧ p.2 ∈ t ∧ R p.1 p.2 := by
  simp only [pairs, mem_filter, mem_product, and_assoc]

theorem rows (s : Finset α) (t : Finset β) (R : α → β → Prop) :
    #(pairs s t R) = ∑ a ∈ s, card (keep t (R a)) := by
  unfold pairs
  simp only [keep, card_eq_sum_ones, sum_filter, sum_product]

theorem transpose (s : Finset α) (t : Finset β) (R : α → β → Prop) :
    #(pairs s t R) = #(pairs t s fun b a => R a b) := by
  rw [rows, rows]
  simp only [keep, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem row_bound {s : Finset α} {t : Finset β} {R : α → β → Prop}
    (h : ∀ a ∈ s, card (keep t (R a)) ≤ n) : #(pairs s t R) ≤ #s * n := by
  rw [rows]
  simpa only [smul_eq_mul] using sum_le_card_nsmul s (fun a => card (keep t (R a))) n h

theorem prune {s : Finset α} {t : Finset β} {R : α → β → Prop}
    (hn : 0 < n) (h : #(pairs s t R) ≤ m * n) :
    #s ≤ #(keep s fun a => card (keep t (R a)) ≤ n) + m := by
  let bad := s.filter fun a => ¬ card (keep t (R a)) ≤ n
  have h₁ : #bad * n ≤ #(pairs s t R) := by
    calc
      _ = ∑ _ ∈ bad, n := by simp
      _ ≤ ∑ a ∈ bad, card (keep t (R a)) := by
        apply sum_le_sum
        exact fun a ha => (lt_of_not_ge (mem_filter.mp ha).2).le
      _ = #(pairs bad t R) := (rows ..).symm
      _ ≤ _ := by
        apply card_le_card
        intro p hp
        obtain ⟨ha, hb, hr⟩ := mem_pairs.mp hp
        exact mem_pairs.mpr ⟨(mem_filter.mp ha).1, hb, hr⟩
  have u := Nat.le_of_mul_le_mul_right (h₁.trans h) hn
  apply le_trans _ (Nat.add_le_add_left u _)
  apply split_card
  intro a ha
  by_cases e : #(keep t (R a)) ≤ n
  · exact .inl (mem_keep.mpr ⟨ha, e⟩)
  · exact .inr (mem_filter.mpr ⟨ha, e⟩)

variable {X : Type*}

/-- An ordered edge relation with at most one possible second coordinate. -/
def Single (E : Finset (X × X)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p.2 = q.2

theorem Single.bound {E : Finset (X × X)} (h : Single E) {A : Finset (X × X)}
    (sub : A ⊆ E) (t : Finset X) (hit : ∀ p ∈ A, p.1 ∈ t) : #A ≤ #t :=
  card_le_card_of_injOn Prod.fst (fun p hp => hit p hp)
    (fun p hp q hq e => Prod.ext e (h p (sub hp) q (sub hq) e))

theorem hit_bound {E : Finset (X × X)} {t : Finset X}
    (hit : ∀ p ∈ E, p.1 ∈ t ∨ p.2 ∈ t)
    (cost : ∀ x ∈ t, #(E.filter (fun p => p.1 = x)) ≤ n)
    (rev : ∀ p ∈ E, p.swap ∈ E) :
    #E ≤ 2 * #t * n := by
  rw [mul_assoc, two_mul]
  let A := E.filter fun p => p.1 ∈ t
  let B := E.filter fun p => p.2 ∈ t
  have ha : #A ≤ #t * n := by
    apply via A t (fun x p => p.1 = x)
    · exact fun p hp => ⟨p.1, (mem_filter.mp hp).2, rfl⟩
    · intro x hx
      apply le_trans _ (cost x hx)
      exact card_le_card fun p hp => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hb : #B ≤ #A :=
    card_le_card_of_injOn Prod.swap (fun p hp =>
      mem_filter.mpr ⟨rev p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
      (fun _ _ _ _ e => Prod.swap_injective e)
  apply le_trans _ (Nat.add_le_add ha (hb.trans ha))
  apply split_card
  intro p hp
  exact (hit p hp).imp (fun h => mem_filter.mpr ⟨hp, h⟩)
    (fun h => mem_filter.mpr ⟨hp, h⟩)

theorem Single.cost {E : Finset (X × X)} (h : Single E) (x : X) :
    #(E.filter fun p => p.1 = x) ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨ph, a⟩ := mem_filter.mp hp
  obtain ⟨qh, b⟩ := mem_filter.mp hq
  exact Prod.ext (a.trans b.symm) (h p ph q qh (a.trans b.symm))

variable [MetricSpace X] [Fintype X]

/-- Charge a set of ordered pairs to its distinct metric lines. -/
theorem line_bound (E : Finset (X × X)) (hne : ∀ p ∈ E, p.1 ≠ p.2)
    (cost : ∀ L : Set X, #(E.filter fun p => line p.1 p.2 = L) ≤ n) :
    #E ≤ #(lines X) * n :=
  via E (lines X) (fun L p => line p.1 p.2 = L)
    (fun p hp => ⟨_, line_mem (hne p hp), rfl⟩) (fun L _ => cost L)

end MetricLines
