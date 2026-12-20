import Conjectures.FourierEnergyOrder
import Conjectures.FourierEnergyCost
import Conjectures.FourierSampleResult

/-! A center of large energy is detected with probability at least one half. -/

namespace FourierDim.Energy
open Finset Circuits ABSS
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] [Fintype G]
variable {S : Finset G} {a : G} {s : ℕ} {u : ℝ}

theorem often (one : 1 ≤ (s:ℝ)) (large : 18 ≤ (s:ℝ)^(0.00025:ℝ)) (hu : 0.0005 ≤ u)
    (card : S.card = s) (gain : Gain S ((s:ℝ)^(0.50025:ℝ)))
    (ha : a ∈ S) (high : (s:ℝ)^(1.00025+2*u) < E S a) :
    1/2 ≤ chance (draw (probability s u)) (seen S a) := by
  obtain ⟨lp,up⟩ := admissible one hu
  refine Sample.hit_half lp up (loop S a) (symm S a) (gain.cap (by positivity) ha)
    (enough one large hu ?_) (small one large hu)
  apply high.le.trans
  have le : E S a ≤ (R S a).card + 2*s := by rw [← edges ha,card]; omega
  exact_mod_cast le

end
end FourierDim.Energy
