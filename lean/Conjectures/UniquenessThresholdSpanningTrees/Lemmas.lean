import Conjectures.UniquenessThresholdSpanningTrees.Critical

/-!
# The numbered lemmas

Some of the lemmas of the written proof are proved in the other files for a parameter `p` for which
each face has almost surely at most one infinite open `A`-cluster. By `ae_Un` this holds for all
`p ∈ [1/2, 1]`. This file states these lemmas without the condition. Lemma 2 is `law_bad_le` and
`ae_Bl`, Lemma 4 is `stable_sep`, Lemma 6 (b) is `aa_ge`, (5.2) is `aa_pS`, Lemma 7 is `UIC_of_gt`, and
Lemma 9 is `ae_Sig_pS`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (law)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} (hM : Big R) {p : ℝ}
include hM

/-- **Lemma 1.** Almost surely each face has exactly one infinite open `A`-cluster. -/
theorem lemma_one (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) : ∀ᵐ ω ∂law (Gr R), Ex ω p ∧ Un ω p :=
  (ae_Ex hM h0 h1).and (ae_Un hM h0 h1)

/-- **Lemma 3.** If `D` is stable, then `P(D, x ∈ Bad) ≤ ε P(D)`. -/
theorem lemma_three (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {D : Set (Om R)} (hm : MeasurableSet D)
    (hD : Stable p D) (x : G) :
    law (Gr R) (D ∩ {ω : Om R | ¬ good ω p x}) ≤ eps R * law (Gr R) D :=
  hD.law_bad_le hM h0 h1 (ae_Un hM h0 h1) hm x

/-- **Lemma 5.** `a ≤ 4 n² a²`. So `a = 0` or `a ≥ 1 / (4 n²)`. -/
theorem lemma_five (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) : aa R p ≤ 4 * (nn : ℝ≥0∞) ^ 2 * aa R p ^ 2 ∧
    (aa R p = 0 ∨ ENNReal.ofReal (1 / (4 * (nn : ℝ) ^ 2)) ≤ aa R p) :=
  ⟨aa_le_sq hM h0 h1 (ae_Un hM h0 h1), aa_jump hM h0 h1 (ae_Un hM h0 h1)⟩

/-- **Lemma 6 (a).** `a(p) = 0` for `p ≥ 1 - 1 / (8 n³)`. -/
theorem lemma_six_a (h0 : 1 - 1 / (8 * (nn : ℝ) ^ 3) ≤ p) (h1 : p ≤ 1) : aa R p = 0 :=
  aa_eq_zero hM h0 h1 (ae_Un hM (le_trans (by norm_num) h0) h1)

/-- **Lemma 6 (c).** The function `a` is left-continuous on `(1/2, 1]`. -/
theorem lemma_six_c (h0 : 1 / 2 < p) (h1 : p ≤ 1) : ContinuousWithinAt (aa R) (Iic p) p :=
  aa_leftContinuous hM h0 (ae_Un hM h0.le h1)

/-- **Lemma 8.** If `(1 - p)^3 ≤ 1 / 33`, then `P(Cr) ≤ 2 ε^{1/2}`. -/
theorem lemma_eight (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (h3 : (1 - p) ^ 3 ≤ 1 / 33) (h : G) (t : Bool) :
    law (Gr R) (Cr R p h t) ≤ 2 * eps R ^ (1 / 2 : ℝ) :=
  law_Cr_le hM h0 h1 h3 (ae_Un hM h0 h1) h t

end UniquenessThresholdSpanningTrees
