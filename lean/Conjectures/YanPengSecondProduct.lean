import Conjectures.YanPengSparsePerfection.Lagrange

/-! Factoring out the contribution at index 2 gives a finite gap
between consecutive complete-host densities. -/

namespace YanPengSparsePerfection

open Finset

variable {r p q : ℕ}

theorem dval_half (hr : 3 ≤ r) (hq : r*r ≤ q) :
    1/2 ≤ dval r q := by
  have le : r ≤ q := (Nat.le_mul_of_pos_right r (by omega : 0 < r)).trans hq
  have pos : 0 < q := by omega
  have k : (r:ℝ)*r ≤ q := by exact_mod_cast hq
  have point : 1 - dval r q ≤ 1/2 := by
    apply (one_sub_dval_le le pos).trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [k,Nat.cast_nonneg r (α:=ℝ)]
  linarith

private noncomputable def rest (r q : ℕ) : ℝ :=
  ∏ i ∈ (range r).erase 2, (1 - (i:ℝ)/q)

private theorem factor (hr : 3 ≤ r) (hq : r ≤ q) :
    dval r q = (1-2/(q:ℝ))*rest r q := by
  have h : 2 ∈ range r := mem_range.mpr (by omega)
  rw [dval_eq_prod hq (by omega)]
  simpa [rest] using (mul_prod_erase (range r) (fun i => 1 - (i:ℝ)/q) h).symm

private theorem rest_le (hr : 3 ≤ r) (hp : r ≤ p) (hq : p ≤ q) :
    rest r p ≤ rest r q := by
  have pos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  apply prod_le_prod₀
  · intro i hi
    have := mem_range.mp (mem_of_mem_erase hi)
    rw [sub_nonneg,div_le_one pos]
    exact_mod_cast (by omega : i ≤ p)
  intro i _
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) pos (Nat.cast_le.mpr hq)) _

theorem dval_gap (hr : 3 ≤ r) (hq : r*r ≤ q) :
    dval r q + 1/((q+1:ℕ):ℝ)^2 ≤ dval r (q+1) := by
  have le : r ≤ q := (Nat.le_mul_of_pos_right r (by omega : 0 < r)).trans hq
  have pos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have lo : 1/2 ≤ rest r q := by
    have cap := dval_half hr hq
    rw [factor hr le] at cap
    have nn : 0 ≤ rest r q := by
      apply prod_nonneg
      intro i hi
      have := mem_range.mp (mem_of_mem_erase hi)
      rw [sub_nonneg,div_le_one pos]
      exact_mod_cast (by omega : i ≤ q)
    exact cap.trans (mul_le_of_le_one_left nn (by simp; positivity))
  have step : 1/((q+1:ℕ):ℝ)^2 ≤ (2/(q:ℝ)-2/((q+1:ℕ):ℝ))*(1/2) := by
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  have nn : 0 ≤ 1-2/((q+1:ℕ):ℝ) := by
    rw [sub_nonneg,div_le_one (by positivity)]
    exact_mod_cast (by omega : 2 ≤ q+1)
  have k : 0 ≤ 2/(q:ℝ)-2/((q+1:ℕ):ℝ) :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) pos (Nat.cast_le.mpr (Nat.le_succ _)))
  rw [factor hr le,factor hr (le.trans (Nat.le_succ _))]
  nlinarith only [step,mul_le_mul_of_nonneg_left lo k,
    mul_le_mul_of_nonneg_left (rest_le hr le (Nat.le_succ _)) nn]

end YanPengSparsePerfection
