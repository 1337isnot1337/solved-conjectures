import Conjectures.MooreRootsScale

/-! Choose a cluster at x by a large divided difference. Its size is
at least one and bounds the penultimate polynomial at x. -/

namespace MooreGap.Roots
open Finset
noncomputable section

variable {k : ℕ} {t x : ℝ} {i : Fin k}

def slot (hk : 0 < k) (x : ℝ) : Fin k := (select hk x).choose

theorem slot_bound (hk : 0 < k) (x : ℝ) :
    1 ≤ |slope k (alpha (slot hk x)) x| ∧
    |p (k-1) x| ≤ |slope k (alpha (slot hk x)) x| := (select hk x).choose_spec

theorem all_roots (hk : 0 < k) (hx : p k x = 0) : x = alpha (slot hk x) := by
  have p := (slot_bound hk x).1
  have h := delta k (alpha (slot hk x)) x
  rw [root,hx,sub_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
    (abs_pos.mp (zero_lt_one.trans_le p)))).symm

def Near (i : Fin k) (t x : ℝ) := |t*(x-alpha i)| ≤ 2

theorem locate (hk : 0 < k) (one : 1 ≤ t) (small : |value k t x| ≤ 1/t) :
    Near (slot hk x) t x := by
  let i := slot hk x
  obtain ⟨pos,cap⟩ := slot_bound hk x
  unfold Near
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le pos)
  rw [← abs_mul]
  have h : t*(x-alpha i)*slope k (alpha i) x = value k t x - p (k-1) x := by
    rw [first_order i,add_sub_cancel_right]
  rw [h]
  apply (abs_sub _ _).trans
  linarith [one_div_le_one_div_of_le zero_lt_one one]

theorem Near.diff (h : Near i t x) (pos : 0 < t) : |x-alpha i| ≤ 2/t := by
  rw [le_div_iff₀ pos,mul_comm,← abs_of_pos pos,← abs_mul]
  exact h

theorem Near.bound (h : Near i t x) (one : 1 ≤ t) : |x| ≤ 4 := by
  have z := h.diff (zero_lt_one.trans_le one)
  have lt : 2/t ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le one)).mpr (by linarith)
  have u := abs_add_le (x-alpha i) (alpha i)
  rw [sub_add_cancel] at u
  linarith [abs_alpha i]

end
end MooreGap.Roots
