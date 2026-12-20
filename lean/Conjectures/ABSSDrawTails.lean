import Conjectures.ABSSDrawExponential

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V Ω : Type} [DecidableEq V] [Fintype Ω] {p : Ω → ℝ}
variable {X T : Finset V} {F : Ω → V → ℝ} {K μ ε : ℝ}

private theorem exact_rate (ep : 0 < ε) (ek : ε ≤ K) (m : ℕ) :
    ((ε/(2*K^2)*K)^2 - ε/(2*K^2)*ε) * m ≤ -ε^2*m/(8*K^2) := by
  have hk := ep.trans_le ek
  field_simp
  nlinarith [show 0 ≤ ε^2 * (m:ℝ) by positivity]

private theorem coefficient (ep : 0 < ε) (ek : ε ≤ K) :
    |ε/(2*K^2)| * K ≤ 1 := by
  have hk := ep.trans_le ek
  rw [abs_of_pos (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

theorem Exchange.mean_upper (h : Exchange X p F) (sub : T ⊆ X)
    (ep : 0 < ε) (ek : ε ≤ K)
    (bound : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z ∧ F ω z ≤ K)
    (mean : ∀ ω, p ω ≠ 0 → ∑ z ∈ X, F ω z ≤ μ*X.card) :
    chance p (fun ω => (μ+ε)*T.card < ∑ z ∈ T, F ω z) ≤ exp (-ε^2*T.card/(8*K^2)) := by
  let t := ε/(2*K^2)
  have ht : 0 ≤ t := by unfold t; positivity
  refine (h.markov (μ:=μ) (t:=t) (b:=t*(μ+ε)) sub bound
    (fun ω hw => mul_le_mul_of_nonneg_left (mean ω hw) ht) (coefficient ep ek) ?_).trans ?_
  · intro ω hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw.le ht
  apply exp_le_exp.mpr
  rw [show t*μ + (t*K)^2 - t*(μ+ε) = (t*K)^2 - t*ε by ring]
  exact exact_rate ep ek _

theorem Exchange.mean_lower (h : Exchange X p F) (sub : T ⊆ X)
    (ep : 0 < ε) (ek : ε ≤ K)
    (bound : ∀ ω, p ω ≠ 0 → ∀ z ∈ X, 0 ≤ F ω z ∧ F ω z ≤ K)
    (mean : ∀ ω, p ω ≠ 0 → μ*X.card ≤ ∑ z ∈ X, F ω z) :
    chance p (fun ω => (∑ z ∈ T, F ω z) < (μ-ε)*T.card) ≤ exp (-ε^2*T.card/(8*K^2)) := by
  let t := ε/(2*K^2)
  have ht : -t ≤ 0 := by unfold t; exact neg_nonpos.mpr (by positivity)
  refine (h.markov (μ:=μ) (t:=-t) (b:=-t*(μ-ε)) sub bound
    (fun ω hw => mul_le_mul_of_nonpos_left (mean ω hw) ht)
    (by rw [abs_neg]; exact coefficient ep ek) ?_).trans ?_
  · intro ω hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left hw.le ht
  apply exp_le_exp.mpr
  rw [show -t*μ + (-t*K)^2 - -t*(μ-ε) = (t*K)^2 - t*ε by ring]
  exact exact_rate ep ek _

end
end ABSS.Draw
