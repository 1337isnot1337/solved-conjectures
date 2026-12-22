import Conjectures.Asides.Xkcd2529Split
import Mathlib.Tactic.Abel

/-! # Three- and four-point tests for the four marked sites -/

namespace MarbleWalk.Example

/-- Signed area test. -/
def col (a b c : Point) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (b.2 - a.2) * (c.1 - a.1)

theorem col_aligned {a b c : Point} (h : a ≠ b) :
    col a b c ↔ aligned a b c = true := by simp [col, aligned, h]

theorem col_shift (p a b c : Point) :
    col (p+a) (p+b) (p+c) ↔ col a b c := by simp [col]

private theorem three_of_col {a b c : Point} {s : Finset Point}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : col a b c) : 3 ≤ score s := by
  apply le_trans _ (hits_le_score ha hb)
  exact Finset.two_lt_card.mpr ⟨a, by simp [hits, ha, aligned, ab], b,
    by simp [hits, hb, aligned, ab, mul_comm], c, Finset.mem_filter.mpr
    ⟨hc, (col_aligned ab).mp h⟩, ab, ac, bc⟩

private theorem col_of_three {a b c d : Point} (nd : [a,b,c,d].Nodup)
    (h : 3 ≤ score {a,b,c,d}) :
    col a b c ∨ col a b d ∨ col a c d ∨ col b c d := by
  obtain ⟨l, hl⟩ := (score_spec {a,b,c,d}).2
  rw [← hl] at h
  simp at nd
  have test {p q r : Point} (ne : p ≠ q) (hp : l.On p) (hq : l.On q) (hr : l.On r) :
      col p q r := (col_aligned ne).mpr (Line.aligned_of_on ne hp hq hr)
  classical
  have thin {x y : Point} : 3 ≤ ({x,y} : Finset Point).card → False :=
    fun e => absurd (le_trans e Finset.card_le_two) (by decide)
  by_cases ha : l.On a <;> by_cases hb : l.On b <;>
    by_cases hc : l.On c <;> by_cases hd : l.On d
  all_goals first
    | exact Or.inl (test nd.1.1 ha hb hc)
    | exact Or.inr (Or.inl (test nd.1.1 ha hb hd))
    | exact Or.inr (Or.inr (Or.inl (test nd.1.2.1 ha hc hd)))
    | exact Or.inr (Or.inr (Or.inr (test nd.2.1.1 hb hc hd)))
    | simp [Line.trace, Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, hd] at h
  all_goals exact (thin h).elim

theorem three_iff {a b c d : Point} (nd : [a,b,c,d].Nodup) :
    3 ≤ score {a,b,c,d} ↔ col a b c ∨ col a b d ∨ col a c d ∨ col b c d := by
  refine ⟨col_of_three nd, ?_⟩
  simp at nd
  rcases nd with ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩
  rintro (h|h|h|h)
  · exact three_of_col (by simp) (by simp) (by simp) ab ac bc h
  · exact three_of_col (by simp) (by simp) (by simp) ab ad bd h
  · exact three_of_col (by simp) (by simp) (by simp) ac ad cd h
  · exact three_of_col (by simp) (by simp) (by simp) bc bd cd h

theorem four_iff {a b c d : Point} (nd : [a,b,c,d].Nodup) :
    4 ≤ score {a,b,c,d} ↔ col a b c ∧ col a b d := by
  let s : Finset Point := {a,b,c,d}
  have size : s.card = 4 := by simpa [s] using List.toFinset_card_of_nodup nd
  have ne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (score_spec s).2
    have all : l.trace s = s := Finset.eq_of_subset_of_card_le
      (fun _ h => (Line.mem_trace.mp h).1) (by rw [hl, size]; exact h)
    have on (p : Point) (hp : p ∈ s) : l.On p :=
      (Line.mem_trace.mp (show p ∈ l.trace s by rw [all]; exact hp)).2
    have test {p : Point} (hp : p ∈ s) : col a b p :=
      (col_aligned ne).mpr (Line.aligned_of_on ne (on a (by simp [s])) (on b (by simp [s])) (on p hp))
    exact ⟨test (by simp [s]), test (by simp [s])⟩
  · rintro ⟨h₁,h₂⟩
    apply le_trans _ (hits_le_score (s := s) (p := a) (q := b) (by simp [s]) (by simp [s]))
    rw [← size]
    apply Finset.card_le_card
    intro r hr
    apply Finset.mem_filter.mpr
    refine ⟨hr, ?_⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · simp [aligned, ne]
    · simp [aligned, ne, mul_comm]
    · exact (col_aligned ne).mp h₁
    · exact (col_aligned ne).mp h₂

end MarbleWalk.Example
