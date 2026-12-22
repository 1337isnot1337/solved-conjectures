import Conjectures.CliqueFreePackingSharpSafe

/-! The two masses removed at a surviving site. The full loss is
charged to the mass statistic. The two disjoint contributions are
recovered from the counter and excess-load statistics. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

namespace Step
variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {s : Step B k V} {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

variable [DecidableEq V]

structure Pruned (s : Step B k V) (b : B) (z : Fin k ⊕ V) : Prop where
  mass : (stats s.G s.after s.next s.a b z).W + s.counterLoss b z + s.loadLoss b z =
    (s.actual b z).W
  energy : (stats s.G s.after s.next s.a b z).Y ≤ (s.actual b z).Y
  counter : (stats s.G s.after s.next s.a b z).J + s.a.K*s.counterLoss b z ≤ (s.actual b z).J
  budget : (stats s.G s.after s.next s.a b z).B ≤ (s.actual b z).B
  variance : (stats s.G s.after s.next s.a b z).Q + s.a.Z*s.loadLoss b z ≤ (s.actual b z).Q

private theorem line_sub (s : Step B k V) (b : B) (z : Fin k ⊕ V) :
    line s.after b z ⊆ line s.D b z := by
  cases z <;> intro i hi <;>
    exact resource_iff.mpr ⟨advance_subset _ _ _ _ _ (resource_iff.mp hi).1,
      (resource_iff.mp hi).2⟩

namespace Valid
variable (h : s.Valid)
include h

private theorem u_zero (hi : i ∈ line s.D b z) (he : i ∉ line s.after b z) :
    s.next.u b z i = 0 := by
  have off : i ∉ support s.after i.1 := by
    intro hi'
    rw [(supported_iff.mp (line_subset _ _ _ hi)).1] at hi'
    cases z <;> exact he (resource_iff.mpr ⟨hi',(resource_iff.mp hi).2⟩)
  have e := le_antisymm (not_lt.mp (mt (h.support_iff i).mpr off)) (h.nonnegative i).1
  rw [Weights.u,e,mul_zero]

private theorem tally_next (b : B) (z : Fin k ⊕ V) (g : Cell B k V → ℝ) :
    tally s.after s.next b z g =
      ∑ i ∈ line s.D b z, s.next.u b z i * g i := by
  exact sum_subset (line_sub _ _ _) fun _ hi he => by rw [h.u_zero hi he,zero_mul]

private theorem actual_eq (hz : z ∈ sites s.after b) :
    s.actual b z =
      let w := fun i => s.next.π b z * s.pre i
      let J := line s.D b z
      ⟨∑ i ∈ J, w i,
       ∑ i ∈ J, w i * s.pressure i,
       ∑ i ∈ J, w i * s.next.counter i,
       ∑ i ∈ J, w i * ∑ j ∈ s.N i, s.pre j * (s.a.K-s.f.counter j-s.mark j),
       ∑ i ∈ J, w i * penalty s.a.R₀ (s.pressure i)⟩ := by
  dsimp only [actual,retained,scores]
  congr 1 <;> refine sum_congr rfl fun i hi => ?_ <;>
    rw [h.pre_eq hz hi]
  all_goals try rw [h.inc_eq]
  all_goals rfl

omit [DecidableEq V] in
private theorem high_counter (i : Cell B k V) :
    s.next.x i * s.next.counter i + s.a.K * s.high i ≤ s.pre i * s.next.counter i := by
  by_cases a : s.a.K ≤ (s.inc i : ℝ)
  · have u : s.next.x i = 0 := by simp [next,not_lt.mpr a]
    rw [u,zero_mul,zero_add,high,ite_eq_left a,mul_comm]
    exact mul_le_mul_of_nonneg_left a (h.pre_nonneg i)
  rw [high,ite_eq_right a,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (h.bounded i) (Nat.cast_nonneg _)

private theorem heavy_penalty (hr₀ : s.a.R₀ ≤ s.a.R) (hi : i ∈ support s.D i.1) :
    s.next.x i * penalty s.a.R₀ (Drift.load (boardNeighbors s.G s.after) s.next.x i) +
      s.a.Z * s.heavy i ≤ s.pre i * penalty s.a.R₀ (s.pressure i) := by
  unfold heavy
  split
  next a =>
    have u : s.next.x i = 0 := by simp [next,not_le.mpr a.2]
    rw [u,zero_mul,zero_add,mul_comm]
    refine mul_le_mul_of_nonneg_left (h.gap.trans ?_) (h.pre_nonneg i)
    have hr : s.a.R₀ ≤ s.a.R := hr₀
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr)
      ((sub_le_sub_right a.2.le _).trans (le_max_left _ _)) 2
  rw [mul_zero,add_zero]
  refine mul_le_mul (h.bounded i) ?_ (sq_nonneg _) (h.pre_nonneg _)
  unfold penalty
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_right (h.decrease hi) _) le_rfl) 2

theorem prune (hr : s.a.R₀ ≤ s.a.R) (hz : z ∈ sites s.after b) : s.Pruned b z := by
  have hp := h.pi_nonneg (before_site hz)
  have hm : (stats s.G s.after s.next s.a b z).W =
      ∑ i ∈ line s.D b z, s.next.u b z i :=
    sum_subset (line_sub _ _ _) fun _ hi he => h.u_zero hi he
  constructor
  · rw [hm,h.actual_eq hz,counterLoss,loadLoss,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Weights.u,← mul_add,← mul_add,← s.split]
  · rw [h.actual_eq hz]
    dsimp only [stats]
    rw [h.tally_next]
    refine sum_le_sum fun i hi => ?_
    have a := line_active hi
    have p : 0 ≤ Drift.load (boardNeighbors s.G s.after) s.next.x i :=
      sum_nonneg fun j _ => (h.nonnegative j).1
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.bounded i) hp)
      (h.decrease a) p (mul_nonneg hp (h.pre_nonneg i))
  · rw [h.actual_eq hz]
    dsimp only [stats,counterLoss]
    rw [h.tally_next,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Weights.u,mul_assoc,mul_left_comm s.a.K,← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.high_counter i) hp
  · rw [h.actual_eq hz]
    dsimp only [stats]
    rw [h.tally_next]
    refine sum_le_sum fun i hi => ?_
    have p : 0 ≤ remaining (boardNeighbors s.G s.after) s.next s.a.K i := by
      refine sum_nonneg fun j hj => mul_nonneg (h.nonnegative j).1 (sub_nonneg.mpr ?_)
      exact h.count (neighbor_mem (advance_neighbors _ _ _ _ _ hj))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.bounded i) hp)
      (h.remaining_bound (line_active hi)) p (mul_nonneg hp (h.pre_nonneg i))
  rw [h.actual_eq hz]
  dsimp only [stats,loadLoss]
  rw [h.tally_next,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Weights.u,mul_assoc,mul_left_comm s.a.Z,← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.heavy_penalty hr (line_active hi)) hp
end Valid
end Step
end
end CliqueFreePacking.Sharp
