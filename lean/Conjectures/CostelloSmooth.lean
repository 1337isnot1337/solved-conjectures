import Conjectures.CostelloTransport
import Conjectures.CostelloGrowth

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q] (s : Finset (ZMod q))

def smooth (f : ZMod q → ℝ) := transport (s:=s) Subtype.val f

theorem smooth_hat (f : ZMod q → ℝ) (t : ZMod q) :
    hat (smooth s f) t = (corr s t:ℂ)*hat f t := by
  rw [smooth,transport_hat,corr,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    div_mul_eq_mul_div]
  congr 1
  change (∑ u : s × s, if leftFreq u = t then hat f (leftFreq u) else 0) = _
  rw [← sum_filter]
  have h : (∑ u ∈ pairs s t, hat f (leftFreq u)) = ∑ _u ∈ pairs s t, hat f t := by
    apply sum_congr rfl
    exact fun u hu => congrArg (hat f) (mem_filter.mp hu).2
  rw [sum_const,nsmul_eq_mul] at h
  exact h

theorem smooth_close (hs : s.Nonempty) {f : ZMod q → ℝ} (hf : UnitRange f)
    {ε : ℝ} (h : ∀ z, ε < ‖hat f z‖ → 1-ε ≤ corr s z) (t : ZMod q) :
    ‖hat (smooth s f) t - hat f t‖ ≤ ε := by
  rw [smooth_hat,← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨ha,hb⟩ := corr_bounds s hs t
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  rcases le_or_gt ‖hat f t‖ ε with h'|h'
  · exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans h'
  · exact (mul_le_of_le_one_right (by linarith) (hat_le hf t)).trans (by linarith [h t h'])

end
end Costello
