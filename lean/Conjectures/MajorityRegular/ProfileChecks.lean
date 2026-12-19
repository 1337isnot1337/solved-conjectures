module

public import Conjectures.MajorityRegular.ProfileMasks

/-!
# Kernel checks on the fifteen planes of total degree 62 through 76
-/

@[expose] public section

namespace RegularMajority.Paired.Counts.Encoding
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 8192
theorem b62 : test 62 := by decide +kernel
theorem b63 : test 63 := by decide +kernel
theorem b64 : test 64 := by decide +kernel
theorem b65 : test 65 := by decide +kernel
theorem b66 : test 66 := by decide +kernel
theorem b67 : test 67 := by decide +kernel
theorem b68 : test 68 := by decide +kernel
theorem b69 : test 69 := by decide +kernel
theorem b70 : test 70 := by decide +kernel
theorem b71 : test 71 := by decide +kernel
theorem b72 : test 72 := by decide +kernel
theorem b73 : test 73 := by decide +kernel
theorem b74 : test 74 := by decide +kernel
theorem b75 : test 75 := by decide +kernel
theorem b76 : test 76 := by decide +kernel
end RegularMajority.Paired.Counts.Encoding

namespace RegularMajority.Paired.Counts
open Encoding
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

lemma combine (f : ℕ → ℕ) (v : ℕ)
    (h62 : f 62 * 10^6 ≤ 0 * v)
    (h63 : f 63 * 10^6 ≤ 0 * v)
    (h64 : f 64 * 10^6 ≤ 0 * v)
    (h65 : f 65 * 10^6 ≤ 0 * v)
    (h66 : f 66 * 10^6 ≤ 0 * v)
    (h67 : f 67 * 10^6 ≤ 0 * v)
    (h68 : f 68 * 10^6 ≤ 0 * v)
    (h69 : f 69 * 10^6 ≤ 0 * v)
    (h70 : f 70 * 10^6 ≤ 0 * v)
    (h71 : f 71 * 10^6 ≤ 0 * v)
    (h72 : f 72 * 10^6 ≤ 0 * v)
    (h73 : f 73 * 10^6 ≤ 0 * v)
    (h74 : f 74 * 10^6 ≤ 1 * v)
    (h75 : f 75 * 10^6 ≤ 2 * v)
    (h76 : f 76 * 10^6 ≤ 1 * v) :
    tsum (fun i => f (62+i)) 15 * 10^6 ≤ 4 * v := by
  have e : tsum (fun i => f (62+i)) 15 =
      0 + f 62 + f 63 + f 64 + f 65 + f 66 + f 67 + f 68 + f 69 + f 70 + f 71 + f 72 + f 73 + f 74 + f 75 + f 76 := rfl
  rw [e]
  have h := Nat.add_le_add h62 h63
  have h := Nat.add_le_add h h64
  have h := Nat.add_le_add h h65
  have h := Nat.add_le_add h h66
  have h := Nat.add_le_add h h67
  have h := Nat.add_le_add h h68
  have h := Nat.add_le_add h h69
  have h := Nat.add_le_add h h70
  have h := Nat.add_le_add h h71
  have h := Nat.add_le_add h h72
  have h := Nat.add_le_add h h73
  have h := Nat.add_le_add h h74
  have h := Nat.add_le_add h h75
  have h := Nat.add_le_add h h76
  simp only [Nat.add_mul,zero_mul,zero_add] at h ⊢
  exact le_trans h (by omega)

lemma planeBound {n : ℕ} (hl : 62 ≤ n) (hu : n ≤ 76) (h : test n) :
    slice n * 10^6 ≤ allowance n * (two * (vol * den)) := by
  simpa only [Nat.mul_assoc] using sufficient hl hu h

theorem deficit :
    tsum (fun i => slice (62+i)) 15 * 10^6 ≤ 4 * two * vol * den := by
  rw [Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_assoc two]
  exact combine slice (two * (vol * den))
    (planeBound (n := 62) (by decide) (by decide) b62)
    (planeBound (n := 63) (by decide) (by decide) b63)
    (planeBound (n := 64) (by decide) (by decide) b64)
    (planeBound (n := 65) (by decide) (by decide) b65)
    (planeBound (n := 66) (by decide) (by decide) b66)
    (planeBound (n := 67) (by decide) (by decide) b67)
    (planeBound (n := 68) (by decide) (by decide) b68)
    (planeBound (n := 69) (by decide) (by decide) b69)
    (planeBound (n := 70) (by decide) (by decide) b70)
    (planeBound (n := 71) (by decide) (by decide) b71)
    (planeBound (n := 72) (by decide) (by decide) b72)
    (planeBound (n := 73) (by decide) (by decide) b73)
    (planeBound (n := 74) (by decide) (by decide) b74)
    (planeBound (n := 75) (by decide) (by decide) b75)
    (planeBound (n := 76) (by decide) (by decide) b76)

end RegularMajority.Paired.Counts
