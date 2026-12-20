import Conjectures.ABSSCostLine

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

def err (γ : ℝ) := 100*γ*A.K^2

theorem err_small {γ : ℝ} (pos : 0 ≤ γ) : 100*γ ≤ A.err γ :=
  le_mul_of_one_le_right (by positivity) A.ksq

theorem drift_line {γ : ℝ} {ω : V → Option V} (h : A.Good γ ω)
    (small : A.delta^2 ≤ γ) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (1-A.θ)*S.energy A.K b x - (32*A.θ/(Real.log A.K*A.m))*S.score b x - A.err γ*A.B ≤
      (A.update ω).energy A.K b x := by
  have nb := (Nat.cast_nonneg _).trans (S.line_size A.sh b x)
  have pb : 0 ≤ A.B := by linarith
  have k : A.K ≤ A.K^2 := by nlinarith [A.k1]
  have z := mul_le_mul small k A.pk.le ((sq_nonneg _).trans small)
  have lo := mul_le_mul_of_nonneg_left z pb
  have g := mul_le_mul_of_nonneg_right (A.err_small ((sq_nonneg _).trans small)) pb
  have diff := (abs_le.mp (h.strength b x hx)).1
  change -(γ*A.B) ≤ _ at diff
  apply le_trans _ (A.energy_new ω hx)
  have u := A.pay_line hx
  unfold err at g ⊢
  linarith only [diff,u,lo,g,mul_nonneg (mul_nonneg ((sq_nonneg _).trans small)
    (sq_nonneg A.K)) pb]

end Round

end
end ABSS
