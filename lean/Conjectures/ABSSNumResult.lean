import Conjectures.ABSSNumBudget
import Conjectures.ABSSNumCap
import Conjectures.ABSSNumHorizon
import Conjectures.ABSSNumLimits
import Conjectures.ABSSNumRisk

namespace ABSS
open Real Filter
noncomputable section

theorem regime : ∀ᶠ d : ℝ in atTop, ∀ B p : ℝ, d^(1.45:ℝ) ≤ B → B ≤ d^6 →
    d^(-0.01:ℝ)/2 ≤ p → p ≤ 1 →
    Regime B d (2*(((10:ℝ)^12)⁻¹*log d/d)*B) p
      (d^(0.0001:ℝ)) (d^(0.02:ℝ)) (d^(-0.09:ℝ)) (d^(-0.4:ℝ))
      (d^(-0.135:ℝ)) (d^(0.20:ℝ)) (d^(-100:ℝ)) := by
  filter_upwards [Numeric.large] with d h
  intro B p lo hi seed pu
  have dp := h.pos
  have be : d^(0.45:ℝ) ≤ B := (h.power (by norm_num)).trans lo
  have de : d^(0.45:ℝ) ≤ d := (h.power (b:=1) (by norm_num)).trans_eq (rpow_one _)
  have bp := (h.one (by norm_num)).trans be
  have qp := (h.one (by norm_num)).trans (h.minimum lo)
  have pp : 0 < p := lt_of_lt_of_le (by positivity) seed
  have pb := zero_lt_one.trans_le bp
  have pq := zero_lt_one.trans_le qp
  have pm : 0 < p*B/2 := by positivity
  have sd := h.enough de
  have sq := h.enough (h.minimum lo)
  refine ⟨pb,dp,pq,pp,pu,pm,by positivity,h.logK,?_,h.one (by norm_num),
    by positivity,?_,h.tiny,h.upper pb seed,h.narrow lo seed,bp,h.d1,qp,
    by positivity,by positivity,by positivity,?_,?_,?_,h.bound,h.prob,h.rej,
    h.trial,h.reject (be.trans (by linarith only [pb])),h.reject de,h.reject (h.minimum lo),
    h.budget pb hi,h.wide lo,sd,sq,h.square,h.slack pb,h.overlap⟩
  · exact lt_of_not_ge (fun e => by
      have z := log_nonpos (show 0 ≤ d^(0.0001:ℝ) by positivity) e
      linarith only [h.logK,z])
  · rw [mul_div_cancel₀ _ pm.ne']
  · exact le_trans (by norm_num) (h.enough be)
  · exact le_trans (by norm_num) sd
  · exact le_trans (by norm_num) sq

end
end ABSS
