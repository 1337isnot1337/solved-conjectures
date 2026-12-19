import Conjectures.NonpowerWordCommonPeriod

/-! Exact mass accounting on infinite sequences. The part left outside
an initial segment after an insertion is the smaller of the new part
and the previous last entry of that segment. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {s a : ℝ}

theorem antitone_delete (hx : Antitone x) (i : ℕ) : Antitone (rankDelete i x) := by
  intro j k hjk
  apply hx
  split <;> split <;> omega

theorem antitone_insert (hx : Antitone x) (a : ℝ) : Antitone (rankInsert a x) := by
  apply antitone_nat_of_succ_le
  rintro (_|k)
  · rw [rankInsert,rankInsert]
    exact max_le_max (hx (by omega)) (min_le_left _ _)
  rw [rankInsert,rankInsert]
  exact max_le_max (hx (by omega)) (min_le_min le_rfl (hx (by omega)))

theorem head_delete (x : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    headSum m (rankDelete i x) = headSum (m+1) x - x i := by
  unfold headSum
  induction m,hi using Nat.le_induction with
  | base =>
    rw [sum_range_succ,add_sub_cancel_right]
    exact sum_congr rfl fun j hj => by rw [rankDelete,ite_eq_left (mem_range.mp hj)]
  | succ m hm ih =>
    rw [sum_range_succ,ih,sum_range_succ (n := m+1),rankDelete,ite_eq_right (not_lt.mpr hm)]
    ring

theorem head_insert (hx : Antitone x) (a : ℝ) (m : ℕ) :
    headSum (m+1) (rankInsert a x) + min a (x m) = headSum (m+1) x + a := by
  unfold headSum
  induction m with
  | zero =>
    rw [sum_range_one,sum_range_one,rankInsert,min_comm,max_add_min]
  | succ m ih =>
    have hs : min (x (m+1)) (min a (x m)) = min a (x (m+1)) := by
      rw [min_left_comm,min_eq_left (hx (Nat.le_succ m))]
    have he := max_add_min (x (m+1)) (min a (x m))
    rw [hs] at he
    rw [sum_range_succ (n := m+1),sum_range_succ (f := x) (n := m+1),rankInsert]
    linarith

theorem sum_delete (hn : ∀ i, 0 ≤ x i) (hs : HasSum x s) (i : ℕ) :
    HasSum (rankDelete i x) (s - x i) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := rankDelete i x) (fun _ => hn _)]
  have ht := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds (x := x i))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop i] with m hm
  exact (head_delete x i m hm).symm

theorem sum_insert (hn : ∀ i, 0 ≤ x i) (hx : Antitone x) (hs : HasSum x s) (ha : 0 ≤ a) :
    HasSum (rankInsert a x) (s+a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (insert_nonneg hn a),
    ← tendsto_add_atTop_iff_nat 1]
  have hz := (tendsto_const_nhds (x := a)).min hs.summable.tendsto_atTop_zero
  rw [min_eq_right ha] at hz
  have ht := ((hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    (tendsto_const_nhds (x := a))).sub hz
  rw [sub_zero] at ht
  exact ht.congr fun m => (eq_sub_of_add_eq (head_insert hx a m)).symm

end
end FerayNonpower
