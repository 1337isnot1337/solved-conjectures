import Conjectures.PCFDrawMask
import Conjectures.PCFEraseGood
import Conjectures.PCFScaleDefs

/-! Late choices and unfilled slots are charged to the discard bound.
The ignored suffix of the schedule contributes at most 2ε times the test size. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {draw : V → W → Option C}
  {Q k R q m r J : ℕ} {α a ε : ℝ} {f : V → Option C} {u : V → W}
  {σ : V → Fin R} {ω : Tape V C} {S : Finset V}

theorem outside_mask (kept : ∀ x c, f x = some c → draw x (u x) = some c)
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    ((S ∩ outOfMask (uniformMask A draw R J) (assemble V C W R ((u,σ),ω))
      (stage N A f σ ω r)).card:ℝ) ≤ ε*S.card := by
  apply le_trans _ loss
  apply Nat.cast_le.mpr
  apply card_le_card
  apply mask_losses _ _ S
  · intro x c e
    exact mem_uniformMask.mpr (.inl (kept x c e))
  intro x c not_late
  exact mem_uniformMask.mpr (.inr (Classical.byContradiction not_late))

theorem final_holes (s : Scale a α ε R q m r J)
    (sched : Scheduled f σ S S.card (ε^2))
    (loss : ((trouble A J ω (stage N A f σ ω r) (past f σ r S)).card:ℝ) ≤ ε*S.card) :
    ((holes (stage N A f σ ω r) S).card:ℝ) ≤ 3*ε*S.card := by
  let _ : NeZero R := ⟨s.rpos.ne'⟩
  have top := sched.left_upper le_rfl r s.rR
  rw [s.r_time] at top
  have cap : ε ≤ 1 := by nlinarith only [s.apos,s.asmall,s.alpha,s.small]
  have pair : ε^2 ≤ ε := pow_le_of_le_one s.pos.le cap (by decide : 2 ≠ 0)
  apply (Nat.cast_le.mpr (stage_holes (N:=N) (A:=A) f σ ω r J S)).trans
  rw [Nat.cast_add]
  linarith only [loss,top,mul_le_mul_of_nonneg_right pair (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]

end
end PCF
