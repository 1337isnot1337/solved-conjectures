import Conjectures.Asides.Xkcd2529Walk
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # An exact integer algorithm for the maximum over all real straight lines -/

namespace MarbleWalk

/-- Equal endpoints select the vertical line. This covers a single marble. -/
def aligned (p q r : Point) : Bool :=
  if p = q then r.1 == p.1
  else (q.1 - p.1) * (r.2 - p.2) == (q.2 - p.2) * (r.1 - p.1)

def hits (s : Finset Point) (p q : Point) : Finset Point :=
  s.filter fun r => aligned p q r

def score (s : Finset Point) : ℕ := s.sup fun p => s.sup fun q => (hits s p q).card

def maximum (N k : ℕ) (w : Path) : ℕ := score (beads N k w)

theorem hits_le_score {s : Finset Point} {p q : Point} (hp : p ∈ s) (hq : q ∈ s) :
    (hits s p q).card ≤ score s :=
  (Finset.le_sup (f := fun t => (hits s p t).card) hq).trans
    (Finset.le_sup (f := fun r => s.sup fun t => (hits s r t).card) hp)

theorem score_le_card (s : Finset Point) : score s ≤ s.card := by
  exact Finset.sup_le fun _ _ => Finset.sup_le fun _ _ =>
    Finset.card_le_card (Finset.filter_subset _ _)

theorem score_mono {s t : Finset Point} (hst : s ⊆ t) : score s ≤ score t := by
  refine Finset.sup_le fun p hp => Finset.sup_le fun q hq => ?_
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hst)).trans
    (hits_le_score (hst hp) (hst hq))

theorem score_pos {s : Finset Point} (hs : s.Nonempty) : 0 < score s := by
  obtain ⟨p, hp⟩ := hs
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨p, by simp [hits, aligned, hp]⟩)
    (hits_le_score hp hp)

theorem two_le_score {s : Finset Point} (hs : 2 ≤ s.card) : 2 ≤ score s := by
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hs
  apply le_trans _ (hits_le_score hp hq)
  exact Finset.one_lt_card.mpr ⟨p, by simp [hits, hp, aligned, hne], q,
    by simp [hits, hq, aligned, hne, mul_comm], hne⟩

theorem score_attained {s : Finset Point} (hs : s.Nonempty) :
    ∃ p ∈ s, ∃ q ∈ s, score s = (hits s p q).card := by
  obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup s hs fun r =>
    s.sup fun t => (hits s r t).card
  obtain ⟨q, hq, h'⟩ := Finset.exists_mem_eq_sup s hs fun t => (hits s p t).card
  exact ⟨p, hp, q, hq, h.trans h'⟩

/-- The unrestricted comparison class includes irrational slopes and intercepts. -/
structure Line where
  a : ℝ
  b : ℝ
  c : ℝ
  proper : a ≠ 0 ∨ b ≠ 0

def Line.On (l : Line) (p : Point) : Prop :=
  l.a * (p.1 : ℝ) + l.b * (p.2 : ℝ) = l.c

noncomputable def Line.trace (l : Line) (s : Finset Point) : Finset Point := by
  classical
  exact s.filter l.On

@[simp] theorem Line.mem_trace {l : Line} {s : Finset Point} {p : Point} :
    p ∈ l.trace s ↔ p ∈ s ∧ l.On p := by
  classical
  simp [Line.trace]

theorem Line.aligned_of_on {l : Line} {p q r : Point} (hne : p ≠ q)
    (hp : l.On p) (hq : l.On q) (hr : l.On r) : aligned p q r = true := by
  simp only [aligned, ite_eq_right hne, beq_iff_eq]
  unfold On at hp hq hr
  have h : ((q.1 : ℝ) - p.1) * (r.2 - p.2 : ℝ) = (q.2 - p.2 : ℝ) * (r.1 - p.1 : ℝ) := by
    rcases l.proper with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((r.2 : ℝ) - p.2) * (hq - hp) - ((q.2 : ℝ) - p.2) * (hr - hp)
    · apply mul_left_cancel₀ hb
      linear_combination ((q.1 : ℝ) - p.1) * (hr - hp) - ((r.1 : ℝ) - p.1) * (hq - hp)
  exact_mod_cast h

theorem Line.trace_le_score (l : Line) (s : Finset Point) : (l.trace s).card ≤ score s := by
  by_cases h : 1 < (l.trace s).card
  · obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp h
    obtain ⟨hps, hpl⟩ := mem_trace.mp hp
    obtain ⟨hqs, hql⟩ := mem_trace.mp hq
    apply le_trans _ (hits_le_score hps hqs)
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hrs, hrl⟩ := mem_trace.mp hr
    exact Finset.mem_filter.mpr ⟨hrs, aligned_of_on ne hpl hql hrl⟩
  · by_cases he : (l.trace s).Nonempty
    · obtain ⟨p, hp⟩ := he
      have := score_pos (s := s) ⟨p, (mem_trace.mp hp).1⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

def Line.vertical (x : ℤ) : Line := ⟨1, 0, x, Or.inl one_ne_zero⟩

theorem exists_line (p q : Point) : ∃ l : Line, ∀ r, aligned p q r = true → l.On r := by
  by_cases hpq : p = q
  · subst q
    exact ⟨Line.vertical p.1, by simp [Line.On, Line.vertical, aligned]⟩
  have ne : (q.2 : ℝ) - p.2 ≠ 0 ∨ (p.1 : ℝ) - q.1 ≠ 0 := by
    by_contra! h
    exact hpq (Prod.ext (Int.cast_inj.mp (sub_eq_zero.mp h.2))
      (Int.cast_inj.mp (sub_eq_zero.mp h.1)).symm)
  refine ⟨⟨(q.2 : ℝ) - p.2, (p.1 : ℝ) - q.1,
    (q.2 - p.2 : ℝ) * p.1 + (p.1 - q.1 : ℝ) * p.2, ne⟩, ?_⟩
  intro r hr
  simp only [aligned, ite_eq_right hpq, beq_iff_eq] at hr
  have hr' : ((q.1 : ℝ) - p.1) * (r.2 - p.2 : ℝ) =
      (q.2 - p.2 : ℝ) * (r.1 - p.1 : ℝ) := by exact_mod_cast hr
  simp only [Line.On]
  linear_combination -hr'

/-- A genuine maximum over real lines, including the empty configuration. -/
theorem score_spec (s : Finset Point) :
    (∀ l : Line, (l.trace s).card ≤ score s) ∧
    ∃ l : Line, (l.trace s).card = score s := by
  refine ⟨fun l => l.trace_le_score s, ?_⟩
  by_cases hs : s.Nonempty
  · obtain ⟨p, _, q, _, eq⟩ := score_attained hs
    obtain ⟨l, hl⟩ := exists_line p q
    refine ⟨l, le_antisymm (l.trace_le_score s) ?_⟩
    rw [eq]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hrs, h⟩ := Finset.mem_filter.mp hr
    exact Line.mem_trace.mpr ⟨hrs, hl r h⟩
  · refine ⟨Line.vertical 0, le_antisymm (Line.trace_le_score _ _) ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact le_trans (score_le_card _) (Nat.zero_le _)

theorem maximum_le (N k : ℕ) (w : Path) : maximum N k w ≤ k := by
  apply le_trans (score_le_card _)
  exact (List.toFinset_card_le _).trans (marks_length N k w).le

theorem two_le_maximum {N k : ℕ} (hN : 0 < N) (hk : 2 ≤ k) {w : Path}
    (hw : SAW (N * k) w) : 2 ≤ maximum N k w :=
  two_le_score (by rw [beads_card hN hw]; exact hk)

end MarbleWalk
