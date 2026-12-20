import Conjectures.YanPengSharpPower

namespace YanPengSparsePerfection
namespace Sharp
open Finset

variable {r t h m n : ℕ} {U K : Finset (Fin t)}

noncomputable def coreSize (r t : ℕ) := ⌈root r t⌉₊ * (r-1) + 1

theorem core_size_lower (hr : 3 ≤ r) (ht : 1 ≤ t) : r ≤ coreSize r t := by
  have hh : 1 ≤ ⌈root r t⌉₊ := by
    exact_mod_cast (root_ge hr ht).trans (Nat.le_ceil _)
  have le := Nat.le_mul_of_pos_left (r-1) hh
  unfold coreSize
  omega

theorem core_size_upper (hr : 3 ≤ r) (ht : 1 ≤ t) :
    (coreSize r t:ℝ) ≤ 2*(r:ℝ)*root r t := by
  have h := root_ge hr ht
  have p : 0 ≤ root r t := zero_le_one.trans h
  have b : (⌈root r t⌉₊:ℝ) ≤ 2*root r t := by linarith only [Nat.ceil_lt_add_one p,h]
  have rpos : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  rw [coreSize,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  linarith only [h,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr rpos)]

theorem core_fits (hr : 3 ≤ r) (ht : 1 ≤ t) (big : (2*r)^2 ≤ t) :
    coreSize r t ≤ t := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (core_size_upper hr ht) 2
  rw [mul_pow] at h
  have b : (2*(r:ℝ))^2 ≤ t := by exact_mod_cast big
  have e := h.trans (mul_le_mul b (root_square hr ht) (sq_nonneg _) (Nat.cast_nonneg _))
  have k : (coreSize r t:ℝ) ≤ t := by nlinarith only [e,Nat.cast_nonneg (α:=ℝ) t]
  exact_mod_cast k

theorem scales (hr : 3 ≤ r) (ht : 1 ≤ t) :
    ((coreSize r t:ℝ)^r + t) ≤
    ((2*(r:ℝ))^r+1)*(t:ℝ)^((r:ℝ)/(r-1)) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (core_size_upper hr ht) r
  rw [mul_pow] at h
  rw [← root_edges,add_mul,one_mul]
  exact add_le_add h ((root_pow hr t).symm.le.trans
    (pow_le_pow_right₀ (root_ge hr ht) (Nat.sub_le _ _)))

end Sharp
end YanPengSparsePerfection
