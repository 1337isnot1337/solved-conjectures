import Conjectures.EventualComplementRecords
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-!
The liminf in Question 5.1, arXiv:2610.35027. Extended reals distinguish
a genuine finite value from either infinite endpoint.
-/

namespace EventualComplement
open Filter

/-- The two infinite subsets of the nonnegative integers may miss or
repeat sums in an arbitrary finite initial segment. -/
theorem question_5_1 (A B : Set ℕ) (ha : A.Infinite) (hb : B.Infinite)
    (h : ∀ᶠ n : ℕ in atTop, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    let f := fun n => (((count A n : ℝ) * count B n - n : ℝ) : EReal)
    ⊥ < liminf f atTop ∧ liminf f atTop < ⊤ := by
  intro f
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  obtain ⟨hlo, C, hhi⟩ := bounded_excess ha hb hm
  constructor
  · apply lt_of_lt_of_le (EReal.bot_lt_coe (-(m:ℝ)))
    refine le_liminf_of_le (h := Eventually.of_forall ?_)
    intro n
    apply EReal.coe_le_coe_iff.mpr
    have h' : (n:ℝ) + 1 ≤ (count A n:ℝ) * count B n + m := by exact_mod_cast hlo n
    linarith
  apply lt_of_le_of_lt _ (EReal.coe_lt_top (C:ℝ))
  apply liminf_le_of_frequently_le'
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, h'⟩ := hhi N
  refine ⟨n, hn, EReal.coe_le_coe_iff.mpr ?_⟩
  have h'' : (count A n:ℝ) * count B n ≤ (n:ℝ)+C := by exact_mod_cast h'
  linarith

end EventualComplement
