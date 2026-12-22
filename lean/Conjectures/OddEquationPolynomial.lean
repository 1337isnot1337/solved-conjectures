import Conjectures.OddEquationEstimate

namespace OddEquation
open Finset
noncomputable section

open Filter

theorem Law.freq_mul (e : Law) {n : ℕ} (f : Fin n → ℝ) (s : ℝ) :
    e.freq (fun j => s*f j) = s^(e.d+1) * e.freq f := by
  rw [Law.freq,Law.freq,count_smul,mul_div_assoc]

def Law.two (e : Law) (H : Steps) (t : ℝ) (n : ℕ) :=
  e.freq (fun j => (1+t*H.sample n j)/2) + e.freq (fun j => (1-t*H.sample n j)/2)

theorem Law.two_eq (e : Law) (H : Steps) (t : ℝ) (n : ℕ) :
    e.two H t n = (2:ℝ)⁻¹^(e.d+1) * (e.freq (H.plus t n)+e.freq (H.plus (-t) n)) := by
  rw [Law.two,mul_add,← e.freq_mul,← e.freq_mul]
  congr 2 <;> funext j <;> unfold Steps.plus <;> ring

namespace Model
variable {e : Law} {H : Steps} (M : Model e H True)

theorem two_rate : ∀ᶠ n : ℕ in atTop, 0 < e.sizeCount n ∧ ∀ t : ℝ, |t| ≤ 1 →
    Err n M.R (e.two H t n) ((2:ℝ)⁻¹^e.d * (1-M.κ*t^e.d)) := by
  apply M.large.mono
  rintro n ⟨hn,hd,hp⟩
  refine ⟨hp,fun t ht => ?_⟩
  rw [e.two_eq,show (2:ℝ)⁻¹^e.d * (1-M.κ*t^e.d) =
    (2:ℝ)⁻¹^(e.d+1)*(2*(1-M.κ*t^e.d)) by rw [pow_succ];ring]
  apply (M.relative hn hd ht (.inr trivial)).unit
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by norm_num)

include M in
theorem two_strict (t : ℝ) (ht : |t| ≤ 1) (hnz : t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, e.two H t n < (2:ℝ)⁻¹^e.d := by
  have hp : 0 < t^e.d := lt_of_le_of_ne (e.even.pow_nonneg _) (pow_ne_zero _ hnz).symm
  have hh : 0 < (2:ℝ)⁻¹^e.d - (2:ℝ)⁻¹^e.d*(1-M.κ*t^e.d) := by
    rw [show ∀ x y : ℝ, x-x*(1-y)=x*y by intros;ring]
    exact mul_pos (by positivity) (mul_pos M.good hp)
  apply (((eventually_ge_atTop 1).and M.two_rate).and (eventually_mul hh M.R)).mono
  exact fun n h => (h.1.2.2 t ht).below h.1.1 h.2

end Model

/-- Theorem 1. A single error constant works for all real perturbations in the unit ball. -/
theorem perturbation_formula (e : Law) :
    ∃ (H : Steps) (κ C : ℝ), Q κ ∧ 0 < κ ∧ 0 ≤ C ∧
    (∀ᶠ n : ℕ in atTop, 0 < e.sizeCount n ∧ ∀ t : ℝ, |t| ≤ 1 →
      |e.two H t n - (2:ℝ)⁻¹^e.d * (1-κ*t^e.d)| ≤ C/n) ∧
    ∀ t : ℝ, |t| ≤ 1 → t ≠ 0 → ∀ᶠ n : ℕ in atTop, e.two H t n < (2:ℝ)⁻¹^e.d := by
  obtain ⟨H,⟨M⟩⟩ := single e
  refine ⟨H,M.κ,M.R,M.rational,M.good,M.R_nonneg,?_,M.two_strict⟩
  apply ((eventually_ge_atTop 1).and M.two_rate).mono
  exact fun n h => ⟨h.2.1,fun t ht => (le_div_iff₀ (Nat.cast_pos.mpr h.1)).mpr (h.2.2 t ht)⟩

end
end OddEquation
