import Conjectures.EightCycleStrong
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable {β₀ N₀ : ℝ}

theorem cube (hn : 1 ≤ N₀) (hb : β₀ ≤ 1/3) :
    N₀^2 ≤ (N₀^(1-β₀))^3 := by
  have ht : 0 ≤ N₀ := by linarith
  rw [← Real.rpow_natCast _ 2,← Real.rpow_mul_natCast ht]
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num
  linarith

theorem large (hn : (32:ℝ)^6 ≤ N₀) (hb : β₀ ≤ 1/3) :
    32 * Real.sqrt N₀ ≤ N₀^(1-β₀) := by
  have ht : 1 ≤ N₀ := by norm_num at hn;linarith
  have hp : 0 < N₀ := by linarith
  have hr : 32^3 ≤ Real.sqrt N₀ :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num at *;assumption)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  apply le_trans _ (cube ht hb)
  calc
    _ = 32^3 * Real.sqrt N₀ * N₀ := by
      rw [show (32 * Real.sqrt N₀)^3 =
        32^3 * Real.sqrt N₀ * (Real.sqrt N₀)^2 by ring,Real.sq_sqrt hp.le]
    _ ≤ Real.sqrt N₀ * Real.sqrt N₀ * N₀ := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt hp.le,sq]

variable [Fintype α]

/-- Positive direction with a uniform coefficient at and below 1/3. -/
theorem positive (G : SimpleGraph α) (hn : 32^6 ≤ Fintype.card α)
    (hb : β₀ ≤ 1/3) (he : (Fintype.card α : ℝ)^(2-β₀) ≤ edges G) :
    ∃ H ≤ G, Bipartite H ∧ Ordinary H ∧ Incident H ∧
      (Fintype.card α : ℝ)^(2-2*β₀) / 147520 ≤ edges H := by
  have hn' : 0 < Fintype.card α := lt_of_lt_of_le (by decide) hn
  have hp : (0:ℝ) < Fintype.card α := by exact_mod_cast hn'
  have hv : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast hn'
  have hl : (32:ℝ)^6 ≤ Fintype.card α := by exact_mod_cast hn
  rw [show 2-β₀ = 1-β₀+1 by ring,Real.rpow_add_one hp.ne'] at he
  rw [show 2-2*β₀ = (1-β₀)*(↑(2:ℕ) : ℝ) by push_cast;ring,Real.rpow_mul_natCast hp.le]
  exact quadratic G hn' he (large hl hb) (cube hv hb)

end
end EightCycle
