import Conjectures.GrinshpanQuadraticClosure

/-!
# The quadratic summand in the cubic estimate

In f times the quadratic remainder, extract the term of degree two
of f before applying coefficient majorization. This retains the gain
δ T(n−2), used at n = 6. X cancels the negative linear coefficient
of the quadratic expression.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {F : ℝ → Series} {n : ℕ}

section
variable {R : Type} [CommRing R]

def quadPart (g : PowerSeries R) (a : R) := X + C a * g^2 - g

private theorem quad_one {g : PowerSeries R} (a : R) (hg : constantCoeff g = 0)
    (h₁ : coeff 1 g = 1) : coeff 1 (quadPart g a) = 0 := by
  rw [quadPart,map_sub,map_add,coeff_C_mul,h₁,sq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,hg]

private theorem quad_high (g : PowerSeries R) (a : R) (hn : 1 < n) :
    coeff n (quadPart g a) = a * coeff n (g^2) - coeff n g := by
  rw [quadPart,map_sub,map_add,coeff_C_mul,coeff_X,ite_eq_right hn.ne',zero_add]

theorem mul_quad (g : PowerSeries R) (a : R) (hn : 1 ≤ n) :
    coeff n (g * quadPart g a) = coeff (n-1) g + a * coeff n (g^3) - coeff n (g^2) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  rw [show g * quadPart g a = g * X + C a * g^3 - g^2 by unfold quadPart; ring,
    map_sub,map_add,coeff_C_mul,coeff_succ_mul_X,Nat.add_sub_cancel]

end

theorem quad_major (h : DirectFlow F) :
    Major (quadPart (F 0) (coeff 2 (F 0))) (quadPart koebe 2) := by
  intro n
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  rcases (show n = 0 ∨ n = 1 ∨ 1 < n by omega) with rfl|rfl|hn
  · simp [quadPart,h₀,koebe_zero]
  · rw [quad_one _ h₀ h₁,quad_one _ koebe_zero (by simp [koebe_first]),norm_zero]
  have hh := quadratic h hn
  rw [Bound,quadratic_coeff h₀ h₁ hn,real_two hn] at hh
  rw [quad_high _ _ hn,quad_high _ _ hn]
  exact hh

theorem erase_major (hf : Major f koebe) (k : ℕ) :
    Major (f - C (coeff k f) * X^k) (koebe - C (coeff k koebe) * X^k) := by
  intro n
  rw [map_sub,map_sub,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hn : n = k
  · subst n
    simp
  simpa only [ite_eq_right hn,sub_zero] using hf n

private theorem gain {g : Series} {G : PowerSeries ℝ} (hf : Major f koebe)
    (hg : Major g G) (hn : 2 ≤ n) :
    ‖coeff n (f*g)‖ ≤ coeff n (koebe*G) - delta f * coeff (n-2) G := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have hh := ((erase_major hf 2).mul hg) (m+2)
  rw [sub_mul,sub_mul,map_sub,map_sub,mul_assoc (C _) _ g,mul_assoc (C _) _ G,
    coeff_C_mul,coeff_C_mul,coeff_X_pow_mul,coeff_X_pow_mul,koebe_first] at hh
  rw [Nat.add_sub_cancel,delta]
  calc
    _ ≤ ‖coeff (m+2) (f*g) - coeff 2 f * coeff m g‖ + ‖coeff 2 f * coeff m g‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (coeff (m+2) (f*g) - coeff 2 f * coeff m g) (coeff 2 f * coeff m g)
    _ ≤ _ := by
      rw [norm_mul]
      push_cast at hh
      linarith only [hh,mul_le_mul_of_nonneg_left (hg m) (norm_nonneg (coeff 2 f))]

def cubicSum (n : ℕ) : ℝ := 2 * coeff n (koebe^3) - coeff n (koebe^2) + (n:ℝ) - 1
def quadraticSum (n : ℕ) : ℝ := 2 * coeff n (koebe^2) - (n:ℝ)

theorem cubic_slack (h : DirectFlow F) (hn : 6 ≤ n) :
    ‖coeff n (F 0 * quadPart (F 0) (coeff 2 (F 0)))‖ ≤
      cubicSum n - delta (F 0) * quadraticSum (n-2) := by
  have hh := gain (direct_major h) (quad_major h) (show 2 ≤ n by omega)
  rw [mul_quad koebe _ (by omega),quad_high _ _ (by omega),koebe_first,koebe_first,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hh
  rw [cubicSum,quadraticSum]
  linarith only [hh]

theorem quadraticSum_nonneg (h : DirectFlow F) (hn : 2 ≤ n) : 0 ≤ quadraticSum n := by
  have hh := (quad_major h).nn n
  rw [quad_high _ _ hn,koebe_first] at hh
  exact hh

end
end Grinshpan.Linear
