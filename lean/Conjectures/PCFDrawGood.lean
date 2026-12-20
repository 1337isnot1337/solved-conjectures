import Conjectures.PCFDrawLoss

/-! Meeting the deterministic requirements before erasing collisions. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}

theorem stage_adequate (s : Scale a α ε R q m r J)
    (kept : ∀ x c, f x = some c → draw x (u x) = some c)
    (sched : Scheduled f σ S S.card (ε^2))
    (sing : 25*ε*S.card ≤ ((singles (stage N A f σ ω r) S).card:ℝ))
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    Sufficient (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
      (stage N A f σ ω r) S ε :=
  ⟨sing,final_holes s sched loss,outside_mask kept loss⟩

end
end PCF
