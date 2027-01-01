import HookQuadratic

/-! # The numerical constants in the long-row comparison -/

namespace HookAudit.Long

variable {m n i k : ℤ}

theorem amplification (mi : 0 ≤ m) (np : 0 < n) (hp : 2*n ≤ 5*i)
    (kk : 0 ≤ k) (limit : 1000*k ≤ m*n)
    {w : ℤ} (lower : (m*i)^7*m^2*i ≤ 524288*30^7*w) :
    6*(2*k)^7*m^2*i^3 ≤ n^2*w := by
  have ii : 0 ≤ i := by omega
  have q : (1000*k)^7*(2*n)^5 ≤ (m*n)^7*(5*i)^5 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) limit _)
      (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by positivity)
  have ratio : 524288*30^7*6*(2*k)^7*i^2 ≤ n^2*(m*i)^7 := by
    apply le_of_mul_le_mul_left _ (show 0 < 5^5*n^5 by positivity)
    calc
      _ ≤ i^2*((1000*k)^7*(2*n)^5) := by
        ring_nf
        nlinarith only [show 0 ≤ k^7*i^2*n^5 by positivity]
      _ ≤ i^2*((m*n)^7*(5*i)^5) := mul_le_mul_of_nonneg_left q (sq_nonneg _)
      _ = _ := by ring
  nlinarith only [mul_le_mul_of_nonneg_right ratio (show 0 ≤ m^2*i by positivity),
    mul_le_mul_of_nonneg_left lower (sq_nonneg n)]

theorem high_amplification (mi : 0 ≤ m) (np : 0 < n) (hp : 19*n ≤ 20*i)
    (kk : 0 ≤ k) (limit : 1000*k ≤ m*n)
    {w : ℤ} (lower : (m*i)^7*m^2*i ≤ 524288*30^7*w) :
    500*(2*k)^7*m^2*i^3 ≤ n^2*w := by
  have ii : 0 ≤ i := by omega
  have q : (1000*k)^7*(19*n)^5 ≤ (m*n)^7*(20*i)^5 :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) limit _)
      (pow_le_pow_left₀ (by positivity) hp _) (by positivity) (by positivity)
  have ratio : 524288*30^7*500*(2*k)^7*i^2 ≤ n^2*(m*i)^7 := by
    apply le_of_mul_le_mul_left _ (show 0 < 20^5*n^5 by positivity)
    calc
      _ ≤ i^2*((1000*k)^7*(19*n)^5) := by
        ring_nf
        nlinarith only [show 0 ≤ k^7*i^2*n^5 by positivity]
      _ ≤ i^2*((m*n)^7*(20*i)^5) := mul_le_mul_of_nonneg_left q (sq_nonneg _)
      _ = _ := by ring
  nlinarith only [mul_le_mul_of_nonneg_right ratio (show 0 ≤ m^2*i by positivity),
    mul_le_mul_of_nonneg_left lower (sq_nonneg n)]

theorem small_absorb (mi : 0 ≤ m) (np : 0 < n) (hp : 2*n ≤ 5*i)
    (kk : 0 ≤ k) (limit : 1000*k ≤ m*n)
    {w : ℤ} (gain : 6*(2*k)^7*m^2*i^3 ≤ n^2*w) :
    64*m*(2*k)^8 ≤ w := by
  have ii : 0 ≤ i := by omega
  have h : 32*k*n^2 ≤ m*i^3 := by
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 3) mi
    nlinarith only [l,mul_le_mul_of_nonneg_right limit (sq_nonneg n),
      show 0 ≤ k*n^2 by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  nlinarith only [gain,mul_le_mul_of_nonneg_left h (show 0 ≤ k^7*m by positivity),
    show 0 ≤ k^8*m*n^2 by positivity]

theorem large_absorb (np : 0 < n) (hp : 2*n ≤ 5*i) (kk : 0 ≤ k)
    {w y : ℤ} (gain : 500*(2*k)^7*m^2*i^3 ≤ n^2*w)
    (cost : n*y ≤ 61*m^2*i^3) :
    8*(2*k)^7*y ≤ n*w := by
  have ii : 0 ≤ i := by omega
  apply le_of_mul_le_mul_left _ np
  nlinarith only [gain,mul_le_mul_of_nonneg_left cost (show 0 ≤ k^7 by positivity),
    show 0 ≤ k^7*m^2*i^3 by positivity]

end HookAudit.Long
