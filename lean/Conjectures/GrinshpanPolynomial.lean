import Conjectures.GrinshpanPrescribe
import Conjectures.GrinshpanComposition
import Mathlib.RingTheory.PowerSeries.Trunc

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

theorem poly (q : PowerSeries ℂ) (f : PowerSeries ℂ) (P : ℕ) :
    (trunc (P+1) q).eval₂ C f = initial f q P :=
  eval₂_trunc_eq_sum_range _ _ _ _

theorem poly_eq {q : Polynomial ℂ} (hq : q.natDegree ≤ P) (f : PowerSeries ℂ) :
    q.eval₂ C f = initial f (q : PowerSeries ℂ) P := by
  have h := poly (q : PowerSeries ℂ) f P
  rwa [trunc_coe_eq_self (Nat.lt_succ_of_le hq)] at h

/-- Formal-power-series version of the first-column reduction. The three
majorizations are hypotheses. In particular the analytic inequalities on
univalent functions are not implied by formal normalization. -/
theorem reduce (hf0 : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hg0 : constantCoeff g = 0)
    (hf : Major f koebe) (hg : Major g positiveInverse)
    (h1 : First f g koebe inverse P) (q : Polynomial ℂ) (hq : q.natDegree ≤ P)
    (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤
    ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ := by
  rw [poly_eq hq]
  exact composition hf0 hf1 (controlled hf hg hg0 h1) _ hn

/-- For Koebe, each column is realized by a single polynomial of degree at
most P, simultaneously for all output indices above P. -/
theorem sharp (hk : 0 < k) (hp : k ≤ P) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ P ∧
      (∀ i ≤ P, coeff i (q.eval₂ C (embed koebe)) = if i = k then 1 else 0) ∧
      ∀ n, P < n → ‖coeff n (q.eval₂ C (embed koebe))‖ = weight n P k := by
  obtain ⟨q,hq,he⟩ := prescribe hk hp
  refine ⟨trunc (P+1) q,Nat.le_of_lt_succ (natDegree_trunc_lt q P),?_⟩
  rw [poly]
  exact ⟨hq,he⟩

end
end Grinshpan
