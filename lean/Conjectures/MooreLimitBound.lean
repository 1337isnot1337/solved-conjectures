import Conjectures.MooreLimitPower

/-! Assemble the logarithmic bounds on every irreducible factor
while retaining one bin assignment for the full spectrum. -/

namespace MooreGap.Limit
open Filter Real Topology Roots
noncomputable section

variable {k : ℕ} {d : ℕ → ℕ} {r : ℕ → ℝ} {R : ℕ → Multiset ℝ}

def scale (d : ℕ) : ℝ := √((d:ℝ)-1)

theorem scale_sq {n : ℕ} (hn : 1 ≤ n) : scale n ^ 2 = (n:ℝ)-1 :=
  sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hn))

theorem small_gap (hk : 4 ≤ k) (grow : Tendsto d atTop atTop)
    (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε) :
    ∀ᶠ n in atTop, r n ≤ scale (d n)^(k-2) := by
  filter_upwards [grow.eventually_ge_atTop 4,gap (1/2) (by norm_num),
    (sqrt_growth grow).eventually_ge_atTop 1] with n hn le one
  have big : (4:ℝ) ≤ d n := by exact_mod_cast hn
  rw [← sqrt_eq_rpow] at le
  apply le.trans
  refine le_trans ?_ (pow_le_pow_right₀ (a:=scale (d n)) one (show 2 ≤ k-2 by omega))
  rw [scale_sq (by omega)]
  exact (sqrt_le_iff).mpr (by constructor <;> nlinarith)

theorem assignment (hk : 4 ≤ k) (grow : Tendsto d atTop atTop)
    (nn : ∀ n, 0 ≤ r n) (gap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r n ≤ (d n:ℝ)^ε)
    (bound : ∀ n, ∀ x ∈ R n, |F ((d n:ℝ)-1) k x| ≤ r n) :
    ∃ (C : ℝ) (b : ℕ → ℝ → Fin k), 0 < C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ R n, |x - scale (d n) * alpha (b n x)| ≤ 2) ∧
      (∀ x ∈ R n, |x - (scale (d n) * alpha (b n x) - weight (b n x))| ≤ C / scale (d n)) ∧
      ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ R n) → Clustered S (b n) (log (scale (d n)))
        (log (8+C*r n) / log (scale (d n))) := by
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨C,pos,cl⟩ := clusters (k:=k) (by omega)
  have up : Tendsto (fun n => scale (d n)) atTop atTop := sqrt_growth grow
  refine ⟨C,?_⟩
  suffices ∀ᶠ n in atTop, ∃ b : ℝ → Fin k,
      (∀ x ∈ R n, |x - scale (d n) * alpha (b x)| ≤ 2) ∧
      (∀ x ∈ R n, |x - (scale (d n) * alpha (b x) - weight (b x))| ≤ C / scale (d n)) ∧
      ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ R n) → Clustered S b (log (scale (d n)))
        (log (8+C*r n) / log (scale (d n))) by
    obtain ⟨b,hb⟩ := Filter.skolem.mp this
    exact ⟨b,pos,hb⟩
  filter_upwards [up.eventually cl,up.eventually_gt_atTop 1,up.eventually_ge_atTop C,
    grow.eventually_ge_atTop 1,small_gap hk grow gap] with n h ht hc hn small
  obtain ⟨b,loc,pair⟩ := h (r n) (nn n) small
  rw [scale_sq hn] at loc pair
  have tp : 0 < scale (d n) := zero_lt_one.trans ht
  have far (x) (hx : x ∈ R n) : |x - scale (d n) * alpha (b x)| ≤ 2 :=
    shift_bound _ _ ((loc x (bound n x hx)).trans ((div_le_one tp).mpr hc))
  refine ⟨b,far,fun x hx => loc x (bound n x hx),fun S hs => ?_⟩
  apply clustered (by omega) ht (le_add_of_nonneg_right (mul_nonneg pos.le (nn n)))
    (fun x hx => far x (hs x hx))
  intro x hx y hy eq
  exact (pair x y (bound n x (hs x hx)) (bound n y (hs y hy)) eq).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity))

end
end MooreGap.Limit
