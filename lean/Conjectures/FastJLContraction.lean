import Conjectures.FastJLFiber

/-!
Output restrictions contract ℓ¹. Input restrictions contract ℓ∞.
When both restrictions occur on one layer, they contract ℓ².
-/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {s t : Finset I} {x : V I} {r : ℕ} {ρ z : ℝ}

def Through {J : Type} (g : I → J) (x : V I) :=
  ∃ s, Thin g s ∧ On s x

theorem flip_on (a : Signs I) (h : On s x) : On s ((flip a).act x) :=
  h.of_zero fun i hi => by simp [hi]
theorem flip_l1 (a : Signs I) (x : V I) : l1 ((flip a).act x) = l1 x := by
  simp [l1]
theorem Through.flip {J : Type} {g : I → J} (h : Through g x) (a : Signs I) :
    Through g ((FastJL.flip a).act x) := by
  obtain ⟨s,hs,ho⟩ := h
  exact ⟨s,hs,flip_on a ho⟩

namespace Layer
variable (L : Layer I r ρ)

theorem left (hρ : 0 ≤ ρ) (ht : Thin L.g t) (x : V I) :
    l1 (part t (L.A.act x)) ≤ ρ * l1 x := by
  let q (j : L.J) := ρ * ∑ i ∈ fiber L.f univ j, |x i|
  have hq (j : L.J) : 0 ≤ q j := by unfold q; positivity
  rw [part_mass,l1,← fiber_sum L.f univ (fun i => |x i|),mul_sum]
  exact thin_sum ht hq (L.row x)

theorem right (hρ : 0 ≤ ρ) (h : Through L.f x) (hz : 0 ≤ z)
    (ht : ∀ i, |x i| ≤ z) (i : I) : |L.A.act x i| ≤ ρ*z := by
  obtain ⟨s,hs,ho⟩ := h
  have hh := (L.row x i).trans (mul_le_mul_of_nonneg_left (gate_max ho hs hz ht _) hρ)
  linarith

theorem corner (hρ : 0 ≤ ρ) (h : Through L.f x) (ht : Thin L.g t) :
    len (part t (L.A.act x)) ≤ ρ * len x := by
  obtain ⟨s,hs,ho⟩ := h
  let q (j : L.J) := ρ^2 * ∑ i ∈ fiber L.f univ j, x i^2
  have hq (j : L.J) : 0 ≤ q j := by unfold q; positivity
  have h₁ (i : I) : 8*(L.A.act x i)^2 ≤ q (L.g i) := by
    have hh := pow_le_pow_left₀ (by positivity) (L.row x i) 2
    rw [mul_pow,mul_pow,sq_abs] at hh
    have he := mul_le_mul_of_nonneg_left (gate_l1 ho hs (L.g i)) (sq_nonneg ρ)
    unfold q
    linarith
  rw [len_le (mul_nonneg hρ (len_nn x)),part_en,mul_pow,len_sq,en,
    ← fiber_sum L.f univ (fun i => x i^2),mul_sum]
  exact thin_sum ht hq h₁

end Layer
end
end FastJL
