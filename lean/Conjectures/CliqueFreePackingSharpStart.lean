import Conjectures.CliqueFreePackingSharpHistory

/-! The initial statistics on one line of a full board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ} {D : B → Board k V}
    {G : SimpleGraph V} {a : Rates} {b : B} {z : Fin k ⊕ V} {d : ℝ}

def initial (D : B → Board k V) : Weights B k V :=
  ⟨uniform D,fun _ => 0,fun _ _ => 1,fun _ _ => 1⟩

theorem initial_pi (D : B → Board k V) (b z) : (initial D).π b z = 1 := by
  cases z <;> rfl

theorem initial_w (D : B → Board k V) : (initial D).w = uniform D := by
  funext i
  simp [Weights.w,initial]

theorem initial_trace (hp : ∀ v, ∃! b, v ∈ (D b).part) (deg : Degree G d)
    (he : a.R₀ = d/k) (hk : 1 ≤ a.K)
    (unit : ∑ i ∈ line D b z, uniform D i = 1) :
    Traced a 0 (stats G D (initial D) a b z) ((initial D).π b z) := by
  have hc (i) : Drift.load (boardNeighbors G D) (uniform D) i ≤ a.R₀ :=
    (uniform_load hp deg i).trans_eq he.symm
  have nn (i) := (uniform_bounds D i).1
  have start : ∑ i ∈ line D b z, (initial D).u b z i = 1 := by
    simp only [Weights.u,initial_pi,one_mul]
    exact unit
  have hu (i) : 0 ≤ (initial D).u b z i := by
    rw [Weights.u,initial_pi,one_mul]
    exact nn i
  rw [initial_pi]
  refine traced_zero start ?_ ?_ ?_ ?_ (stats_nn G nn (fun i _ => ?_) ?_)
  · exact (sum_le_sum (s:=line D b z) fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (hu i)).trans_eq (by rw [← sum_mul,start,one_mul])
  · simp [stats,tally,initial]
  · have cost (i) : remaining (boardNeighbors G D) (initial D) a.K i ≤ a.K*a.R₀ := by
      simp only [remaining,initial,Nat.cast_zero,sub_zero,← sum_mul]
      rw [mul_comm a.K]
      exact mul_le_mul_of_nonneg_right (hc i) (zero_le_one.trans hk)
    exact (sum_le_sum (s:=line D b z) fun i _ =>
      mul_le_mul_of_nonneg_left (cost i) (hu i)).trans_eq (by rw [← sum_mul,start,one_mul])
  · refine sum_eq_zero fun i _ => ?_
    have h : Drift.load (boardNeighbors G D) (initial D).x i ≤ a.R₀ := hc i
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),mul_zero]
  · simpa [initial] using hk
  rw [initial_pi]
  exact zero_le_one

end
end CliqueFreePacking.Sharp
