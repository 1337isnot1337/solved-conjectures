import Conjectures.TenCycleBase

/-! The size, point degree, and two-step route conditions on a finite
sample of the original lines. -/
namespace DukeErdosRodlTenCycles.Sample
open Finset

variable {Λ P : Type} [Fintype P] [DecidableEq P]

structure Good (pts : Λ → Finset P) (r Q D : ℕ) (T : Finset Λ) : Prop where
  lower : Q*D ≤ 2*T.card
  upper : T.card ≤ 2*(Q*D)
  degree : ∀ a, (T.filter fun ℓ => a ∈ pts ℓ).card ≤ 2*D
  routes : ∀ a b, a ≠ b →
    ((Zset (fun i : ↥T => pts i.1) a b).card : ℝ) < (D:ℝ)/r^12

end DukeErdosRodlTenCycles.Sample
