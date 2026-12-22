import Conjectures.Asides.Xkcd2529Train
import Conjectures.Asides.Xkcd2529Near

/-! # A lower bound on the chance that all the marbles line up -/

namespace MarbleWalk.Perfect
open Finset Bridges
open scoped Classical
noncomputable section

variable {N k : ℕ}

theorem sum_lower (hN : 0 < N) (r : ℕ) :
    (bridges N).card * (∑ v ∈ classes N, (group N v).card^(r+1)) ≤ H N (r+2) := by
  let X := (classes N).biUnion fun v => train N v (r+1)
  have f : (↑(classes N) : Set Point).PairwiseDisjoint (fun v => train N v (r+1)) := by
    intro v _ u _ hne
    exact disjoint_left.mpr fun _ hv hu => hne (train_unique hv hu)
  have hx : X.card = ∑ v ∈ classes N, (group N v).card^(r+1) := by
    unfold X
    rw [card_biUnion f]
    exact sum_congr rfl fun v _ => train_card N v (r+1)
  have hy (w : Path) (hw : w ∈ X) : SAW (N*(r+1)) w := by
    obtain ⟨_,_,hv⟩ := mem_biUnion.mp hw
    exact (train_walk hv).1
  rw [← hx,← combine_card _ _ hy]
  unfold H count
  apply card_le_card
  intro w hw
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hw
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hb
  exact all_on hN ha hv

theorem bridge_lower (hN : 0 < N) (hk : 2 ≤ k) :
    (bridges N).card^k ≤ H N k * (N+1)^(2*(k-2)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := power_mean _ (classes_pos N) (fun v => (group N v).card) r
  rw [← group_sum] at h
  rw [pow_succ',Nat.add_sub_cancel,pow_mul]
  apply (Nat.mul_le_mul_left _ h).trans
  rw [mul_comm ((classes N).card^r),← mul_assoc]
  exact Nat.mul_le_mul (sum_lower hN r) (Nat.pow_le_pow_left (classes_le N) r)

theorem segments (N k : ℕ) : (space (N*k)).card ≤ (space N).card^k := by
  induction k with
  | zero => rw [Nat.mul_zero,pow_zero,space_card];decide
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (submultiplicative _ _).trans (Nat.mul_le_mul_right _ ih)

theorem total_le (hN : 0 < N) (hk : 2 ≤ k) : ((space (N*k)).card:ℝ) ≤
    H N k * (N+1:ℝ)^(2*(k-2)) * Real.exp (k*(12*Real.sqrt N)) := by
  apply le_trans (by exact_mod_cast segments N k :
    ((space (N*k)).card:ℝ) ≤ ((space N).card:ℝ)^k)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (same_length N hN) k).trans
  rw [mul_pow,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast bridge_lower hN hk

def probability (N k : ℕ) := (H N k:ℝ) / (space (N*k)).card

theorem probability_lower (hN : 0 < N) (hk : 2 ≤ k) :
    Real.exp (-(k*(12*Real.sqrt N))) / (N+1:ℝ)^(2*(k-2)) ≤ probability N k := by
  have ht := total_le hN hk
  rw [Real.exp_neg,inv_eq_one_div,← div_mul_eq_div_div,probability]
  rw [div_le_div_iff₀ (by positivity) (count_pos _)]
  linarith

theorem log_bounds (hN : 0 < N) (hk : 2 ≤ k) :
    0 ≤ logCount (N*k) - Real.log (H N k) ∧
    logCount (N*k) - Real.log (H N k) ≤ k*(16*Real.sqrt N) := by
  have hp := zero_lt_one.trans_le (H_one hN k)
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hp (Nat.cast_le.mpr (by unfold H count; apply card_filter_le)))
  have h := Real.log_le_log (count_pos _) (total_le hN hk)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul hp.ne' (by positivity),Real.log_pow] at h
  have ht : Real.log (N+1:ℝ) ≤ 2*Real.sqrt N := by
    rw [Real.log_le_iff_le_exp (by positivity),two_mul,Real.exp_add]
    nlinarith [Real.add_one_le_exp (Real.sqrt N),Real.sqrt_nonneg N,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  have hr : (↑(2*(k-2):ℕ):ℝ) ≤ 2*k := by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le k 2)
  have hb := mul_le_mul hr ht (Real.log_nonneg (by simp)) (by positivity)
  unfold logCount
  linarith

end
end MarbleWalk.Perfect
