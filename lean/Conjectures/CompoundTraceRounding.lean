import Conjectures.CompoundTraceExponents

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

def RoundUp (ε : ℝ) (t : ℕ) (w u : ℝ) :=
  0 ≤ u ∧ w ≤ u ^ t ∧ u ^ t ≤ (1+ε/4)^t * w

theorem rounding {ε w u : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) (ht : 0 < t)
    (hs : 16 * (n:ℝ) ≤ t * ε) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hl : y ^ t ≤ 2 ^ (4*n) * w) (hu : w ≤ 2 ^ (4*n) * y ^ t)
    (hr : RoundUp ε t w u) :
    (1-ε) * y ≤ u ∧ u ≤ (1+ε) * y := by
  obtain ⟨h0,hlo,hup⟩ := hr
  have hb := rate_bound he h1 hs
  have hp : 0 ≤ 1+ε/2 := by positivity
  have hd : 0 ≤ 1+ε/4 := by positivity
  have hle : y ≤ (1+ε/2) * u := by
    apply (pow_le_pow_iff_left₀ hy (mul_nonneg hp h0) ht.ne').mp
    rw [mul_pow]
    exact hl.trans (mul_le_mul hb hlo hw (pow_nonneg hp _))
  constructor
  · refine (mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1-ε)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left h0 (by nlinarith)
  have hle' : u ≤ (1+ε/4) * ((1+ε/2) * y) := by
    apply (pow_le_pow_iff_left₀ h0 (mul_nonneg hd (mul_nonneg hp hy)) ht.ne').mp
    rw [mul_pow,mul_pow]
    exact hup.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hy _))) (pow_nonneg hd _))
  refine hle'.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hy

end
end CompoundTrace
