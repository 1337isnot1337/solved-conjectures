import Conjectures.GrinshpanFlowSteps

/-!
# Restoring the endpoint normalizations

The direct factor uses the central binomial coefficient times Hⱼ.
Removing one power of f/z takes a second difference on the Koebe side.
Thus the two trajectory estimates need only one Koebe coefficient formula.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Radial
noncomputable section

variable {p m : ℕ} {f : ℝ → Series} {t : ℝ} {T : ℝ → ℕ → ℝ}

def restored (f : ℝ → Series) (p b : ℕ) (t : ℝ) :=
  C (p.centralBinom:ℂ) * reducedFactor f p b t

theorem coeff_restored (a : Parameters) (f : ℝ → Series) (p b : ℕ) (t : ℝ) (j : ℕ) :
    coeff j (restored f p b t) =
      ((p.centralBinom * a.h j : ℝ):ℂ) * coefficients a f p b t j := by
  rw [restored,coeff_C_mul,coefficients,state,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (a.hp j).ne')]

theorem restored_zero (f : ℝ → Series) (p : ℕ) (t : ℝ) :
    restored f p 0 t = factors (row (f t) (rev (f t))) p := by
  have hp : (p.centralBinom:ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos p).ne'
  rw [restored,reducedFactor,pow_zero,one_mul,← mul_assoc,← map_mul,
    mul_inv_cancel₀ hp,map_one,one_mul]

theorem restored_one (hn : constantCoeff (f t) = 0) (h₁ : coeff 1 (f t) = 1) (p : ℕ) :
    factors (row (f t) (rev (f t))) p = quotient (f t) * restored f p 1 t := by
  have he : quotient (f t) * (1-J (f t)) = 1 := by
    apply X_mul_cancel
    rw [← mul_assoc,X_quotient hn,mul_comm,equation hn h₁,mul_one]
  rw [← restored_zero f p t,restored,restored,reducedFactor,reducedFactor,pow_zero,
    one_mul,pow_one,mul_left_comm (quotient (f t)),← mul_assoc (quotient (f t)),he,one_mul]

/-- The only Koebe coefficient formula needed for the original and reduced factors. -/
def KoebeMass (hp : 0 < p) :=
  ∀ j, coeff j (factors target p) = (scaledData hp).h j

theorem LogFlow.represents (h : LogFlow f) (hp : 0 < p) (hk : KoebeMass hp)
    (w : WeightData (scaledData hp) m (coefficients (directData hp) f p 0) T) :
    Represents (factors (row (f 0) (rev (f 0))) p) (factors target p) m := by
  refine ⟨_,_,_,h.direct hp w,hk,fun j => ?_⟩
  rw [← restored_zero f p 0]
  exact coeff_restored (directData hp) _ _ _ _ _

/-- The remaining Koebe factor after removing the kernel (1-z)⁻². -/
def reducedKoebe (p : ℕ) := (1-X)^2 * factors target p

theorem koebe_split (p : ℕ) : factors target p = kernel * reducedKoebe p := by
  rw [kernel,reducedKoebe,← mul_assoc,← mul_pow,mk_one_mul_one_sub_eq_one,one_pow,one_mul]

theorem KoebeMass.full {hp : 0 < p} (h : KoebeMass hp) (j : ℕ) :
    coeff j (factors target p) = p.centralBinom * (Scalar.H p j : ℝ) := by
  rw [h j]
  change (p.centralBinom:ℝ) * (p * Root.B (2*p+1) j / ((p:ℝ)+j)) = _
  simp [Root.binomial,Scalar.H,Scalar.rise_eq]

private theorem difference (F : PowerSeries ℝ) (j : ℕ) :
    coeff j ((1-X)^2 * F) =
      coeff j F - 2 * (if 1 ≤ j then coeff (j-1) F else 0) +
        (if 2 ≤ j then coeff (j-2) F else 0) := by
  rw [show (1-X)^2 * F = F - 2 * (X * F) + X^2 * F by ring,
    map_add,map_sub,coeff_ofNat_mul,coeff_X_pow_mul']
  cases j with
  | zero => simp
  | succ j => simp [coeff_succ_X_mul]

theorem KoebeMass.reduced {hp : 0 < p} (h : KoebeMass hp) (hp' : 3 ≤ p) (j : ℕ) :
    coeff j (reducedKoebe p) = p.centralBinom * (data hp').h j := by
  rw [reducedKoebe,difference]
  change _ = (p.centralBinom:ℝ) * (Scalar.h p j : ℝ)
  simp only [h.full,Scalar.h]
  split_ifs <;> push_cast <;> ring

theorem LogFlow.one_power (h : LogFlow f) (hp : 3 ≤ p) (hk : KoebeMass (by omega : 0 < p))
    (w : WeightData (data hp) m (coefficients (data hp) f p 1) T) :
    OnePower p m (restored f p 1 0) (reducedKoebe p) := by
  refine ⟨hp,_,_,p.centralBinom,by exact_mod_cast Nat.centralBinom_pos p,
    h.removed hp w,hk.reduced hp,fun j => ?_⟩
  rw [hk.reduced hp]
  exact coeff_restored (data hp) _ _ _ _ _

structure WeightInputs (f : ℝ → Series) : Prop where
  direct : ∀ p (hp : 0 < p) m,
    ∃ T, WeightData (scaledData hp) m (coefficients (directData hp) f p 0) T
  removed : ∀ p (hp : 3 ≤ p) m, Window p m →
    ∃ T, WeightData (data hp) m (coefficients (data hp) f p 1) T

theorem LogFlow.model_of_mass (h : LogFlow f) (w : WeightInputs f)
    (hk : ∀ p (hp : 0 < p), KoebeMass hp)
    (ho : ∀ p j, 0 < p → Outer p j →
      ‖coeff j (row (f 0) (rev (f 0)) p)‖ ≤ coeff j (target p)) :
    Model (row (f 0) (rev (f 0))) := by
  refine ⟨ho,?_,?_⟩
  · intro p m hp
    obtain ⟨_,hw⟩ := w.direct p hp m
    exact h.represents hp (hk p hp) hw
  intro p m hm
  have hp : 3 ≤ p := by unfold Window at hm; omega
  have hn := h.normalized (t := 0) le_rfl
  refine ⟨quotient (f 0),restored f p 1 0,reducedKoebe p,restored_one hn.1 hn.2 p,
    koebe_split p,h.major le_rfl,fun j hj => ?_⟩
  obtain ⟨_,hw⟩ := w.removed p hp j (by unfold Window at *; omega)
  exact h.one_power hp (hk p (by omega)) hw

end
end Grinshpan.Flow.Generating
