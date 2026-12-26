import Conjectures.CillerueloQuasiSidon.StageSeq
import Mathlib.Tactic

/-!
# The retained pairs of two consecutive stages

`Stage.Crs s t μ ν`: the older mark `μ` has a level in the second half of the stage
(`(s.W + 1) / 2 ≤ a < s.W`) and the younger mark `ν` is a mark of `t`. This is the relation used
for an ordinary boundary (positions.md): the pairs discarded are exactly those with an older mark of
the first half of its levels, which `StageSeq.crs_bad` does not count (its hypothesis is
`s.W ≤ 2 a`).

* `crs_valid`: both marks of a retained pair are marks;
* `filter_not_crs_eq_empty`: for `s.W ≤ 2 a`, no pair of `marks a × marks b` is discarded, so
  `StageSeq.crs_bad` holds with a zero count.

The injectivity on these pairs is `Stage.crs_inj` (`StageInj`).
-/

open Finset

open scoped Classical

namespace CillerueloQuasiSidon

namespace Stage

/-- The retained pairs of an ordinary boundary. -/
def Crs (s t : Stage) (μ : s.Mk) (ν : t.Mk) : Prop :=
  (∃ a, (s.W + 1) / 2 ≤ a ∧ a < s.W ∧ μ ∈ s.marks a) ∧ t.Valid ν

theorem crs_valid {s t : Stage} {μ : s.Mk} {ν : t.Mk} (h : Crs s t μ ν) :
    s.Valid μ ∧ t.Valid ν :=
  ⟨by obtain ⟨a, -, ha, hm⟩ := h.1; exact ⟨a, ha, hm⟩, h.2⟩

theorem filter_not_crs_eq_empty (s t : Stage) {a b : ℕ} (ha : a < s.W) (hb : b < t.W)
    (h2 : s.W ≤ 2 * a) :
    ((s.marks a ×ˢ t.marks b).filter fun p => ¬ Crs s t p.1 p.2) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun p hp => not_not.2 ?_
  rw [Finset.mem_product] at hp
  exact ⟨⟨a, by omega, ha, hp.1⟩, b, hb, hp.2⟩

theorem card_not_crs_le (s t : Stage) (ε : ℝ) (hε : 0 < ε) {a b : ℕ} (ha : a < s.W)
    (hb : b < t.W) (h2 : s.W ≤ 2 * a) :
    (((((s.marks a ×ˢ t.marks b).filter fun p : s.Mk × t.Mk => ¬ Crs s t p.1 p.2).card : ℕ) : ℝ) ≤
      ε * (s.marks a).card * (t.marks b).card) := by
  rw [filter_not_crs_eq_empty s t ha hb h2]
  simp only [Finset.card_empty, Nat.cast_zero]
  positivity

end Stage

end CillerueloQuasiSidon
