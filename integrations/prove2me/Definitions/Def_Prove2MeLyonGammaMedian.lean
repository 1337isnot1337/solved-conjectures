import Mathlib

namespace Prove2MeLyonGammaMedian

open MeasureTheory

noncomputable def cdf (a x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t^(a-1)*Real.exp (-t))/Real.Gamma a

def Median (a m : ℝ) : Prop := 0 < m ∧ cdf a m=1/2

end Prove2MeLyonGammaMedian
