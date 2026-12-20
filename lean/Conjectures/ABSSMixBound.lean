import Conjectures.ABSSMix

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem pair_weight {a c : Cell V} (va : S.allowed a) (vc : S.allowed c) :
    0 ≤ S.w a*S.w c ∧ S.w a*S.w c ≤ A.K^2 :=
  ⟨mul_nonneg (A.weight va).1 (A.weight vc).1,
    (mul_le_mul (A.weight va).2 (A.weight vc).2 (A.weight vc).1 A.pk.le).trans_eq
      (sq A.K).symm⟩

theorem mix_err {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    {E : Cell V → Prop} {k l : ℝ}
    (mass : A.hz a + A.hz c + k - (9*A.θ+l) ≤ risk A.P E)
    (ub : risk A.P E ≤ 5*A.H) (pl : 0 ≤ l) :
    A.clip a*A.clip c*clear A.P A.θ E ≤
      (1-k*A.θ)*(S.w a*S.w c) + 35*A.delta^2*A.K^2 + A.θ*A.K^2*l := by
  apply (A.mix_clip va vc mass ub).trans
  have θ2 : A.θ^2 ≤ A.delta^2 := pow_le_pow_left₀ A.ht.le A.th 2
  have w := A.pair_weight va vc
  have n := mul_nonneg A.ht.le pl
  linarith only [mul_le_mul_of_nonneg_right θ2 w.1,
    mul_le_mul_of_nonneg_left w.2 (sq_nonneg A.delta),
    mul_le_mul_of_nonneg_left w.2 n]

theorem edge_mix {a c : Cell V} (va : S.allowed a) (vc : S.allowed c)
    (e : G.edge a c) (b : Bool) :
    A.clip a*A.clip c*clear A.P A.θ (edgeTest G b a c) ≤
      (1-3*A.θ)*(S.w a*S.w c) + 35*A.delta^2*A.K^2 := by
  have h := A.edge_test va vc e b
  simpa only [mul_zero,add_zero] using A.mix_err (k:=3) (l:=0) (E:=edgeTest G b a c)
    va vc (by simpa only [add_zero] using h.1)
    (by linarith [h.2,A.hz_le va,A.hz_le vc,A.h1]) le_rfl

theorem same_mix {a c : Cell V} (va : S.allowed a) (vc : S.allowed c) :
    A.clip a*A.clip c*clear A.P A.θ (sameTest G a c) ≤
      (1-A.θ)*(S.w a*S.w c) + 35*A.delta^2*A.K^2 + A.θ*A.K^2*A.both a c := by
  have h := A.same_test va vc
  simpa only [one_mul] using A.mix_err (k:=1) (l:=A.both a c) (E:=sameTest G a c)
    va vc (by linarith [h.1,A.ht]) (by linarith [h.2,A.hz_le va,A.hz_le vc,A.h1])
    (A.M.risk_nonneg _)

end Round

end
end ABSS
