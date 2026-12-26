module

public import Conjectures.SobolewskiUlasExceptionBlockScale

@[expose] public section
namespace SobolewskiUlasException

/-- Two multiples closer than their common divisor coincide. -/
private theorem block_multiples_eq {d x y : ℕ} (hx : d ∣ x) (hy : d ∣ y)
    (hxy : x < y + d) (hyx : y < x + d) : x = y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have huv : u = v := by
    rcases lt_trichotomy u v with h | h | h
    · have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at H
      omega
    · exact h
    · have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at H
      omega
  rw [huv]

/-- The common block divisor eventually exceeds the combined counting errors. -/
theorem eventual_block_recursion (m c C : ℕ) (hm : 2 ≤ m) (D : ℕ → ℕ)
    (herr : ∀ k : ℕ, c*m^k ≤ D k + C*(k+1) ∧ D k ≤ c*m^k + C*(k+1))
    (hdvd : ∀ k r : ℕ, 12 * 4^r ≤ m^k → 4^r ∣ D k) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → D (k+1) = m * D k := by
  obtain ⟨K, hK⟩ := block_power_grows m (48*((m+2)*C)) hm
  refine ⟨K, ?_⟩
  intro k hk
  obtain ⟨r, hr, hscale⟩ := select_block_scale (m^k)
  have hsmall : C*(k+1+1) + m*(C*(k+1)) < 4^r := by
    have hbound : 48 * (C*(k+1+1) + m*(C*(k+1)) + C*k) < 48 * 4^r := by
      calc
        _ = 48*((m+2)*C)*(k+1) := by ring
        _ < m^k := hK k hk
        _ < _ := hr
    omega
  have hpow : m^k ≤ m^(k+1) := by
    rw [pow_succ]
    have H := Nat.mul_le_mul_left (m^k) (show 1 ≤ m by omega)
    simpa only [Nat.mul_one] using H
  have hdiv : 4^r ∣ D (k+1) ∧ 4^r ∣ D k := by
    rcases hscale with hzero | hlarge
    · subst r
      simp
    · exact ⟨hdvd (k+1) r (hlarge.trans hpow), hdvd k r hlarge⟩
  have hcenter : m*(c*m^k) = c*m^(k+1) := by
    rw [pow_succ]
    ring
  have hlo := Nat.mul_le_mul_left m (herr k).1
  have hhi := Nat.mul_le_mul_left m (herr k).2
  rw [hcenter, Nat.mul_add] at hlo
  rw [Nat.mul_add, hcenter] at hhi
  obtain ⟨hnextlo, hnexthi⟩ := herr (k+1)
  exact block_multiples_eq hdiv.1 (dvd_mul_of_dvd_right hdiv.2 m)
    (by omega) (by omega)

end SobolewskiUlasException
