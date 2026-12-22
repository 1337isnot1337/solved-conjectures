import Conjectures.MooreEvenBasic

/-! All eigenvalues have small square errors, uniformly over factors. -/

namespace MooreGap.Even
open Filter Real Topology Roots
noncomputable section

variable {k : ℕ} {t r : ℝ}

theorem errors (hk : 6 ≤ k) (ht : 1 ≤ t) (hr : r ≤ 2*t) :
    r/t^(k-1) ≤ 2 ∧ t^2 * (r/t^(k-1) * (6*t)) ≤ 12/t := by
  have hp := zero_lt_one.trans_le ht
  have H := pow_le_pow_right₀ ht (show 5 ≤ k-1 by omega)
  have L := pow_le_pow_right₀ ht (show 1 ≤ k-1 by omega)
  rw [pow_one] at L
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    calc
      _ ≤ t^2 * (2*t*(6*t))*t := by gcongr
      _ = 12*t^5 := by ring
      _ ≤ _ := by gcongr

theorem assignment {d : ℕ → ℕ} {r : ℕ → ℝ} {R : ℕ → Multiset ℝ}
    (hk : 6 ≤ k) (grow : Tendsto d atTop atTop)
    (nn : ∀ n, 0 ≤ r n) (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε)
    (bound : ∀ n, ∀ x ∈ R n, |P ((d n:ℝ)-1) k x| ≤ r n) :
    ∃ b : ℕ → ℝ → Fin k, ∀ᶠ n in atTop,
      (∀ x ∈ R n, |x - Limit.scale (d n) * alpha (b n x)| ≤ 2) ∧
      (∀ x ∈ R n, ((d n - 1:ℕ):ℝ) * |x^2 - ((d n - 1:ℕ):ℝ) * alpha (b n x) ^ 2| ≤
        12 / Limit.scale (d n)) ∧
      ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ R n) →
        Limit.Clustered S (b n) (log (Limit.scale (d n)))
          (log (8+2*r n) / log (Limit.scale (d n))) := by
  let b (n : ℕ) (x : ℝ) := slot (k:=k) (by omega) (x / Limit.scale (d n))
  refine ⟨b,?_⟩
  have up : Tendsto (fun n => Limit.scale (d n)) atTop atTop := sqrt_growth grow
  filter_upwards [grow.eventually_ge_atTop 2,up.eventually_gt_atTop 1,
    gap (1/2) (by norm_num)] with n hn ht le
  let t := Limit.scale (d n)
  have pos : 0 < t := zero_lt_one.trans ht
  have sq : t^2 = (d n:ℝ)-1 := Limit.scale_sq (by omega)
  have sm : r n ≤ 2*t := by
    rw [← sqrt_eq_rpow] at le
    have big : (2:ℝ) ≤ d n := by exact_mod_cast hn
    exact le.trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have loc (x) (hx : x ∈ R n) : |x - t * alpha (b n x)| ≤ r n/t^(k-1) :=
    located (by omega) pos (by rw [sq]; exact bound n x hx)
  have err := errors hk ht.le sm
  have far (x) (hx : x ∈ R n) := (loc x hx).trans err.1
  refine ⟨far,fun x hx => ?_,fun S hs => ?_⟩
  · rw [Nat.cast_sub (show 1 ≤ d n by omega),Nat.cast_one,← sq]
    exact (squared ht.le (loc x hx) (far x hx)).trans err.2
  apply Limit.clustered (by omega) ht (le_add_of_nonneg_right (by have := nn n; positivity))
    (fun x hx => far x (hs x hx))
  intro x hx y hy eq
  have l := loc x (hs x hx)
  rw [eq] at l
  have pair := abs_sub_le x (t*alpha (b n y)) y
  rw [abs_sub_comm (t*alpha (b n y)) y] at pair
  refine pair.trans ((add_le_add l (loc y (hs y hy))).trans ?_)
  rw [← add_div,← two_mul]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end
end MooreGap.Even
