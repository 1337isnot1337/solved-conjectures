import Conjectures.Asides.Xkcd2529Straight

/-! # Closed perfect-line counts at the first two spacings -/

namespace MarbleWalk.Perfect
open Finset Filter Topology
noncomputable section
namespace Short

variable {N : ℕ}

theorem segment_count (hN : 0 < N) (hs : N ≤ 2) (v : Point) (k : ℕ) :
    (segment N k v).card = (segment N 0 v).card * (inc N v).card^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [recurrence hN hs,combine_card _ (inc N v) (n := N)
      (fun _ hw => mem_space.mp (mem_filter.mp hw).1),ih,pow_succ,mul_assoc]

theorem split (hN : 0 < N) (k : ℕ) : H N (k+2) = ∑ v ∈ classes N, (segment N k v).card := by
  unfold H count
  have h : Set.MapsTo (step N)
      (↑((space (N*(k+2))).filter fun w => maximum N (k+2) w = k+2) : Set Path)
      (classes N) := fun w hw => (step_valid hN (mem_space.mp (mem_filter.mp hw).1)).1
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun v _ => by rw [filter_filter];rfl

def amount (N i : ℕ) := ∑ v ∈ classes N, if (inc N v).card = i then (segment N 0 v).card else 0

theorem formula (hN : 0 < N) (hs : N ≤ 2) (k : ℕ) :
    H N (k+2) = amount N 1 + amount N 2 * 2^k := by
  have h : ∀ n ∈ [1,2], ∀ v ∈ classes n,
      (inc n v).card = 1 ∨ (inc n v).card = 2 ∨ (segment n 0 v).card = 0 := by decide +kernel
  unfold amount
  rw [split hN,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [segment_count hN hs]
  rcases h N (by simp;omega) v hv with e|e|e <;> simp [e]

theorem amounts :
    amount 1 1 = 12 ∧ amount 1 2 = 0 ∧ amount 2 1 = 36 ∧ amount 2 2 = 64 := by decide +kernel

end Short

theorem one (k : ℕ) (hk : 2 ≤ k) : H 1 k = 12 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Short.formula (by decide) (by decide),Short.amounts.1,Short.amounts.2.1,zero_mul,add_zero]

theorem two (k : ℕ) (hk : 2 ≤ k) : H 2 k = 36 + 16*2^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Short.formula (by decide) (by decide),Short.amounts.2.2.1,Short.amounts.2.2.2,pow_add]
  ring

theorem rate_one : rate 1 = 1 := by
  have h : Tendsto (fun k : ℕ => Real.log (H 1 k) / k) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := Real.log (12:ℝ))).div_atTop tendsto_natCast_atTop_atTop |>.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    simp [one k hk]
  rw [rate,tendsto_nhds_unique (growth_limit (by decide : 0 < 1)) h,Real.exp_zero]

theorem rate_two : rate 2 = 2 := by
  have h : Tendsto (fun k : ℕ => Real.log (H 2 k) / k) atTop (𝓝 (Real.log 2)) := by
    have hl := (tendsto_const_nhds (x := Real.log (52:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := hl.add (tendsto_const_nhds (x := Real.log 2))
    rw [zero_add] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
      rw [le_div_iff₀ (by positivity),mul_comm,← Real.log_pow]
      apply Real.log_le_log (by positivity)
      rw [two k hk]
      push_cast
      linarith [show (0:ℝ) ≤ 2^k by positivity]
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
      have e : (H 2 k:ℝ) ≤ 52*2^k := by
        rw [two k hk]
        push_cast
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
      have hg := Real.log_le_log (zero_lt_one.trans_le (H_one (by decide : 0 < 2) _)) e
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hg
      rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith
  rw [rate,tendsto_nhds_unique (growth_limit (by decide : 0 < 2)) h,Real.exp_log (by norm_num)]

end
end MarbleWalk.Perfect
