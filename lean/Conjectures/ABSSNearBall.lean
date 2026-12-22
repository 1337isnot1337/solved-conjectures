import Conjectures.ABSSNearReach

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Board

variable {A C D : V} {k l : ℕ} {B d Q : ℝ}

theorem ball_card (sh : Shape G B d Q) (k : ℕ) (A : V) :
    ((G.ball k A).card:ℝ) ≤ (1+2*B*d)^k := by
  have step (C : V) : ((Label.read G C).card:ℝ) ≤ 1+2*B*d :=
    (Label.read_size sh C).trans_eq (add_comm _ _)
  have nn : 0 ≤ 1+2*B*d := (Nat.cast_nonneg _).trans (step A)
  induction k with
  | zero =>
    have eq : G.ball 0 A = {A} := by ext; simp [reach,eq_comm]
    simp [eq]
  | succ k ih =>
    have eq : G.ball (k+1) A = (G.ball k A).biUnion (Label.read G) := by
      ext; simp only [mem_ball,reach,mem_biUnion]
    rw [eq,pow_succ]
    calc
      _ ≤ ((∑ C ∈ G.ball k A, (Label.read G C).card:ℕ):ℝ) :=
        Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ ∈ G.ball k A, (1+2*B*d) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun C _ => step C
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ih nn

end Board

end
end ABSS
