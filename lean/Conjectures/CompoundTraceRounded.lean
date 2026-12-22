import Conjectures.CompoundTraceRange

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

def rounded (n b t : ℕ) (w : ℚ) :=
  bisect t w (2*(height n b+1)+t) 0 (2^(height n b+1))

theorem bisect_rounds {ε : ℝ} {w : ℚ} (he : 0 < ε) (h1 : ε ≤ 1)
    (ht : 0 < t) (hn : 0 < n) (hs : 16 * (n:ℝ) ≤ t * ε) (hw : 0 ≤ (w:ℝ)) (hy : 0 ≤ y)
    (hmin : (budget n b)⁻¹ ≤ y) (hmax : y ≤ budget n b)
    (hl : y ^ t ≤ 2 ^ (4*n) * (w:ℝ)) (hu : (w:ℝ) ≤ 2 ^ (4*n) * y ^ t) :
    RoundUp ε t w (rounded n b t w) := by
  let x := (w:ℝ) ^ ((t:ℝ)⁻¹)
  have hx : 0 ≤ x := Real.rpow_nonneg hw _
  have hpow : x ^ t = (w:ℝ) := Real.rpow_inv_natCast_pow hw ht.ne'
  rw [← hpow] at hl hu
  obtain ⟨ha,hb⟩ := bracket he h1 ht hs hx hy hmin hmax hl hu
  let N := height n b+1
  have hb' : x ≤ ((2^N : ℚ):ℝ) := by push_cast; exact hb
  have hr := bisect_bounds ht hx hpow (2*N+t) 0 (2^N) le_rfl (by simpa using hx) hb'
  push_cast at hr
  rw [sub_zero] at hr
  refine ⟨hx.trans hr.1,hpow.symm.le.trans (pow_le_pow_left₀ hx hr.1 _),?_⟩
  rw [← hpow,← mul_pow]
  refine pow_le_pow_left₀ (hx.trans hr.1) (hr.2.trans ?_) _
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (narrow hn he hs ha)

end
end CompoundTrace
