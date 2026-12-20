import Conjectures.ABSSGramPair
import Conjectures.ABSSGramHazard

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}

namespace Round
variable (A : Round S) {i j x : V} {γ : ℝ} {ω : V → Option V}

theorem gram_price (small : A.delta^2 ≤ γ) (m : A.m ≤ A.B) :
    A.θ*(A.Q*A.H) ≤ γ*A.B := by
  have pb := A.pm.trans_le m
  have ht := A.ht
  have ph := A.ph
  have r : A.Q*A.r ≤ A.θ := (mul_le_mul_of_nonneg_right
    (show A.Q ≤ 1+A.d+A.Q by linarith [A.sh.d0]) A.r0).trans A.narrow
  have cap : A.Q ≤ A.B*A.θ := by
    calc
      _ ≤ A.Q*(A.m*A.r) :=
        le_mul_of_one_le_right A.sh.q0 (by linarith [A.k1,A.cap])
      _ = A.m*(A.Q*A.r) := by ring
      _ ≤ _ := mul_le_mul m r (mul_nonneg A.sh.q0 A.r0) pb.le
  calc
    _ ≤ A.θ*(A.B*A.θ*A.H) := by gcongr
    _ ≤ A.θ*(A.B*A.θ*A.H)*A.H := le_mul_of_one_le_right (by positivity) A.h1
    _ = A.delta^2*A.B := by unfold delta; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small pb.le

theorem gram_sum (small : A.delta^2 ≤ γ) (m : A.m ≤ A.B) (hi : i ∈ S.I) :
    A.θ*A.K^2*(∑ j ∈ S.part true (G.g i), A.common i j) ≤ 2*A.err γ*A.B^2 := by
  have ht := A.ht
  have pb := A.pm.trans_le m
  have pg := (sq_nonneg _).trans small
  calc
    _ ≤ A.θ*A.K^2*(2*A.B*(A.Q*A.H)) :=
      mul_le_mul_of_nonneg_left (A.common_bound hi) (by positivity)
    _ = A.θ*(A.Q*A.H)*(2*A.B*A.K^2) := by ring
    _ ≤ γ*A.B*(2*A.B*A.K^2) :=
      mul_le_mul_of_nonneg_right (A.gram_price small m) (by positivity)
    _ ≤ _ := by
      unfold err
      linarith only [mul_nonneg (mul_nonneg pg (sq_nonneg A.K)) (sq_nonneg A.B)]

theorem drift_gram {p : ℝ} (h : A.Good γ ω) (small : A.delta^2 ≤ γ) (pb : 0 < A.B)
    (m : A.m ≤ A.B) (hi : i ∈ S.I) :
    (A.update ω).excess ((1-A.θ)*p) i ≤ S.excess p i + 4*A.err γ*A.B^2 := by
  have pg := (sq_nonneg _).trans small
  have pe : 0 ≤ A.err γ := by unfold err; positivity
  have count : ((S.part true (G.g i)).card:ℝ) ≤ 2*A.B := S.line_size A.sh false i
  let c := p*((G.group (G.g i)).card:ℝ)
  have u := sum_le_sum fun j hj => A.gram_truncate h small pb hi (j:=j) hj c
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at u
  unfold State.excess
  rw [mul_assoc (1-A.θ)]
  apply (sum_le_sum_of_subset_of_nonneg (A.part_sub ω true (G.g i))
    (fun _ _ _ => le_max_right _ _)).trans
  apply u.trans
  dsimp only [c]
  linarith only [mul_le_mul_of_nonneg_right count (mul_nonneg pe pb.le),A.gram_sum small m hi]

end Round
end
end ABSS
