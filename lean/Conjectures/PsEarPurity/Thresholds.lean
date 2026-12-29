import Conjectures.PsEarPurity.Certificates
import Mathlib.Tactic.IntervalCases

/-!
# Exactly two balls: the size thresholds
-/

namespace PsEarPurity

open Finset

/-- The pairs `(d, m)` that remain when there are at least three boundary blocks. -/
def remaining : List (ℕ × ℕ) :=
  [(1, 3), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 3), (4, 4), (4, 5), (4, 6), (5, 3), (5, 4),
    (5, 5), (5, 6), (5, 7), (6, 3)]

/-- Every line of the table for the remaining pairs is correct. -/
theorem table_ok : ∀ x ∈ remaining, (table x.1 x.2).all (certOK x.1 x.2) = true := by
  decide +kernel

/-- Every numerical profile for the remaining pairs is in the table. -/
theorem checkAll_remaining : ∀ x ∈ remaining, checkAll x.1 x.2 = true := by
  decide +kernel

theorem Profile.le_add_two {d m a bp cp q u : ℕ} {l : List (ℕ × ℕ)} {D : List ℕ}
    (h : Profile d m a bp cp q u l D) : m ≤ d + 2 := by
  have h1 : l.length * 2 ≤ (l.map Prod.fst).sum := by
    simpa using List.length_nsmul_le_sum (l.map Prod.fst) 2 (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (h.pairs y hy).2.2)
  have h2 := h.a_pos
  have h3 := h.cp_pos
  have h4 := h.cp_le
  have h5 := h.length_l
  have h6 := h.sum_b
  omega

theorem mem_remaining {d m : ℕ} (h3 : 3 ≤ m) (hm : m ≤ d + 2) (h : d ≤ 5 ∨ d + m ≤ 9) :
    (d, m) ∈ remaining := by
  have hd : d ≤ 6 := by omega
  have hm' : m ≤ 8 := by omega
  interval_cases d <;> interval_cases m <;> first | omega | decide

/-- **Size thresholds.** A PS sphere followed by exactly two PS balls has a pure h-vector if its
dimension `d - 1` is at most four or it has at most nine vertices. -/
theorem HasEars.isPureOSequence_of_two {V : Type*} [DecidableEq V] {d : ℕ}
    {Δ : Finset (Finset V)} (h : HasEars d 2 Δ) (hsmall : d ≤ 5 ∨ #(vertices Δ) ≤ 9) :
    IsPureOSequence d (hVector d Δ) := by
  obtain ⟨P, h⟩ := h
  obtain ⟨L0, h1, h2, h3, -, h5⟩ := h.ears (fun _ => True) fun _ _ _ => trivial
  rcases Nat.lt_or_ge 2 L0.length with hm | hm
  · rcases two_balls_cases h5 h1 h2 h3 Subset.rfl with h6 | ⟨a, bp, cp, q, u, l, D, h6, h7⟩
    · exact h6
    · have h8 := mem_remaining hm h6.le_add_two (by rwa [h3] at hsmall)
      refine h6.isPureOSequence (checkAll_remaining _ h8) (table_ok _ h8) fun j hj => ?_
      rw [← h7, coeff_hPoly (fun s hs => (h5.card_le h1 h2 h3 s hs).2) hj]
  · exact h5.isPureOSequence_of_le_two h1 h2 h3 hm

end PsEarPurity
