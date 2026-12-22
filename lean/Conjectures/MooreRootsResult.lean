import Conjectures.MooreRootsPair

/-! The two cluster estimates used in the trace and discriminant arguments. -/

namespace MooreGap.Roots
open Filter
noncomputable section

theorem clusters {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ t^(k-2) →
    ∃ bin : ℝ → Fin k,
      (∀ a, |F (t^2) k a| ≤ r →
        |a - (t * alpha (bin a) - weight (bin a))| ≤ C / t) ∧
      (∀ a b, |F (t^2) k a| ≤ r → |F (t^2) k b| ≤ r →
        bin a = bin b → |a-b| ≤ C*r/t^(k-1)) := by
  let B : ℝ := 1+4*8^k+2*8^(k-1)
  let C := max 4 B
  have hc : 4 ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by norm_num) hc,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2*(4*(8:ℝ)^k+8^(k-1)))] with t one big
  intro r nn tiny
  have pos := zero_lt_one.trans_le one
  have nk : 0 < k := by omega
  let bin (a : ℝ) := slot nk (a/t)
  have small (a : ℝ) (h : |F (t^2) k a| ≤ r) :=
    scaled_bound (k:=k) nk pos h
  have fine (a : ℝ) (h : |F (t^2) k a| ≤ r) :=
    (small a h).trans (error_bound (k:=k) (by omega) pos tiny)
  have near (a : ℝ) (h : |F (t^2) k a| ≤ r) : Near (bin a) t (a/t) :=
    locate nk one (fine a h)
  refine ⟨bin,?_,?_⟩
  · intro a ha
    rw [show a - (t*alpha (bin a)-weight (bin a)) =
      t*(a/t-alpha (bin a))+weight (bin a) by rw [mul_sub,mul_div_cancel₀ _ pos.ne']; ring]
    exact ((near a ha).shift one (fine a ha)).trans
      (div_le_div_of_nonneg_right (le_max_right 4 B) pos.le)
  intro a b ha hb same
  have h := (near a ha).pair (same.symm ▸ near b hb) one big (small a ha) (small b hb)
  rw [mul_sub,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne',← mul_div_assoc] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc nn) (by positivity))

end
end MooreGap.Roots
