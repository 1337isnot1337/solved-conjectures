import Conjectures.RohrbachMeasureOptimal
import Conjectures.RohrbachNumeric
import Conjectures.PostageMain

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

theorem recovery : ∃ C, Limit C ∧ Recovery C := by
  obtain ⟨C,hC⟩ := Postage.nonnegative (by decide : 2 ≤ 2)
  exact ⟨C,hC,Limit.recovery hC Postage.primes_in_progressions
    (Postage.Lift.lifting (by decide : 2 ≤ 2))⟩

/-- Ordinary two-bases, with zero counted. The optimization includes
all probability measures on the closed unit interval, including atoms. -/
theorem rohrbach :
    IsGreatest admissible beta ∧ 0 < beta ∧ beta ≤ 1 ∧
    Tendsto (fun n : ℕ => (g n:ℝ)^2/n) atTop (𝓝 (2/beta)) ∧
    Tendsto (fun k : ℕ => (reach k:ℝ)/(k:ℝ)^2) atTop (𝓝 (beta/2)) ∧
    2/beta < 5/2 ∧ 35999939169432/89293673918089 ≤ beta/2 ∧
    40316/100000 < beta/2 ∧ Real.pi/8 < beta/2 := by
  obtain ⟨C,hC,hr⟩ := recovery
  obtain ⟨hm,hp,hu,h₁,h₂⟩ := hC.constants hr
  rw [h₁,h₂]
  exact ⟨hm,hp,hu,hC.counted,hC.range_limit,numeric hr hC⟩

theorem ford :
    limsup (fun n : ℕ => (n:ℝ)/(g n:ℝ)^2) atTop = beta/2 ∧
    Real.pi/8 < limsup (fun n : ℕ => (n:ℝ)/(g n:ℝ)^2) atTop := by
  obtain ⟨C,hC,hr⟩ := recovery
  rw [hC.reverse.limsup_eq,(hC.constants hr).2.2.2.2]
  exact ⟨rfl,(numeric hr hC).2.2.2⟩

end
end Rohrbach
