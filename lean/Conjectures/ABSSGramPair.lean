import Conjectures.ABSSGramRestore

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}

namespace Round
variable (A : Round S) {i j x : V} {γ : ℝ} {ω : V → Option V}

theorem gram_expected (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) :
    (A.gram i j).expected A ≤ (1-A.θ)*S.correlation i j +
      (S.line true i).card*(35*A.delta^2*A.K^2) + A.θ*A.K^2*A.common i j := by
  have mix (x : V) (hx : x ∈ S.line true i) :=
    A.same_mix (S.cols hi hj hx).1 (S.cols hi hj hx).2
  have h := sum_le_sum mix
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  exact h

theorem gram_pair (h : A.Good γ ω) (small : A.delta^2 ≤ γ) (pb : 0 < A.B)
    (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) :
    (A.update ω).correlation i j ≤ (1-A.θ)*S.correlation i j +
      A.err γ*A.B + A.θ*A.K^2*A.common i j := by
  have size := mul_le_mul (S.line_size A.sh true i) small (sq_nonneg A.delta)
    (by positivity : 0 ≤ 2*A.B)
  have few : ((A.back ω false (S.line true i)).card:ℝ) ≤ γ*(2*A.B) :=
    (h.groups (G.g i) false).2
  have signal := (abs_le.mp (h.gram i hi j hj)).2
  change _ ≤ γ*A.B at signal
  have pg : 0 ≤ γ := (sq_nonneg _).trans small
  have unit := mul_le_mul_of_nonneg_left A.ksq (mul_nonneg pg pb.le)
  apply (A.gram_new ω hi hj).trans
  unfold err
  linarith only [A.gram_expected hi hj,signal,mul_le_mul_of_nonneg_right size (sq_nonneg A.K),
    mul_le_mul_of_nonneg_right few (sq_nonneg A.K),unit,mul_nonneg pg pb.le]

theorem gram_truncate (h : A.Good γ ω) (small : A.delta^2 ≤ γ) (pb : 0 < A.B)
    (hi : i ∈ S.I) (hj : j ∈ S.part true (G.g i)) (c : ℝ) :
    max ((A.update ω).correlation i j - (1-A.θ)*c) 0 ≤
      max (S.correlation i j-c) 0 + A.err γ*A.B + A.θ*A.K^2*A.common i j := by
  have pg := (sq_nonneg _).trans small
  have pe : 0 ≤ A.err γ := by unfold err; positivity
  have pc := A.common_nonneg i j
  have pt := A.ht
  apply max_le
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (S.correlation i j-c) 0)
      (sub_nonneg.mpr A.small)
    have h2 := mul_le_of_le_one_left (le_max_right (S.correlation i j-c) 0)
      (show 1-A.θ ≤ 1 by linarith)
    linarith only [A.gram_pair h small pb hi hj,h1,h2]
  exact add_nonneg (add_nonneg (le_max_right _ _) (by positivity)) (by positivity)

end Round
end
end ABSS
