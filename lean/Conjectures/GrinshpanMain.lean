import Conjectures.GrinshpanLogarithm
import Conjectures.GrinshpanAnalytic
import Conjectures.GrinshpanError

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}


/-- Data to be supplied by the analytic part of the proof. The second
representation removes one factor on the window of (13). -/
structure Model (r : ℕ → PowerSeries ℂ) : Prop where
  small : ∀ p m, 0 < p → Outer p m → ‖coeff m (r p)‖ ≤ coeff m (target p)
  direct : ∀ p m, 0 < p → Flow.Represents (factors r p) (factors target p) m
  removed : ∀ p m, Window p m → ∃ (u v : PowerSeries ℂ) (V : PowerSeries ℝ),
    factors r p = u * v ∧ factors target p = kernel * V ∧ Major u kernel ∧
      ∀ i ≤ m, Flow.OnePower p i v V

theorem Model.input {r : ℕ → PowerSeries ℂ} (h : Model r) : Input r := by
  refine ⟨h.small,fun p m hp => Flow.squares (h.direct p m hp),?_⟩
  intro p m hw
  obtain ⟨u,v,V,hf,hF,hu,hv⟩ := h.removed p m hw
  exact ⟨u,v,V,hf,hF,hu,fun i hi => Flow.estimate (by unfold Window at hw ⊢; omega : Window p i) (hv i hi)⟩

/-- Conditional coefficient bound. The existence of the model, the inverse
relation and both coefficient majorizations are explicit assumptions. -/
theorem composition_bound (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (hg : constantCoeff g = 0) (hfg : ∀ n, coeff n (initial f g n) = coeff n X)
    (hF : Major f koebe) (hG : Major g positiveInverse) (h : Model (row f g))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ :=
  all_degrees hf hf1 hg hfg hF hG h.input q hq hn

end
end Grinshpan
