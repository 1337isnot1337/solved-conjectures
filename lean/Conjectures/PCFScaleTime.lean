import Conjectures.PCFScaleDefs

/-! Realizing reciprocal times as exact integer slots. -/

namespace PCF
open Real Filter

namespace Parameters

variable {d R k : ℕ}

theorem reciprocal (hr : 0 < R) (div : d ∣ R) :
    ∃ j : ℕ, j ≤ R ∧ 1-(j:ℝ)/R = (d:ℝ)⁻¹ := by
  have hd := Nat.pos_of_dvd_of_pos div hr
  obtain ⟨t,ht⟩ := div
  have le : t ≤ R := (Nat.le_mul_of_pos_left t hd).trans_eq ht.symm
  have pos : (0:ℝ) < R := by exact_mod_cast hr
  have e : (R:ℝ) = d*t := by exact_mod_cast ht
  refine ⟨R-t,Nat.sub_le _ _,?_⟩
  rw [Nat.cast_sub le,← one_div]
  field_simp
  nlinarith only [e]

theorem slots (hr : 0 < R) (div : 10000*k^4096 ∣ R) :
    ∃ q m r : ℕ, r ≤ R ∧ 1-(q:ℝ)/R = 1/10000 ∧
      1-(m:ℝ)/R = ((k:ℝ)⁻¹)^3/1000 ∧ 1-(r:ℝ)/R = ((k:ℝ)⁻¹)^1024 := by
  have dq : 10000 ∣ R := dvd_trans (dvd_mul_right _ _) div
  have dm : 1000*k^3 ∣ R :=
    dvd_trans (mul_dvd_mul (by decide : 1000 ∣ 10000) (pow_dvd_pow k (by decide : 3 ≤ 4096))) div
  have dr : k^1024 ∣ R :=
    dvd_trans (pow_dvd_pow k (by decide : 1024 ≤ 4096)) (dvd_trans (dvd_mul_left _ _) div)
  obtain ⟨q,_,hq⟩ := reciprocal hr dq
  obtain ⟨m,_,hm⟩ := reciprocal hr dm
  obtain ⟨r,hR,ht⟩ := reciprocal hr dr
  refine ⟨q,m,r,hR,?_,?_,?_⟩
  · simpa [one_div] using hq
  · rw [hm,Nat.cast_mul,Nat.cast_pow,inv_pow]
    norm_num [div_eq_mul_inv,mul_comm]
  · rw [ht,Nat.cast_pow,inv_pow]

end Parameters
end PCF
