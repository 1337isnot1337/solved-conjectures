import Mathlib

open scoped Classical

theorem Prove2MeExpanderCutoff.orbit_information_variance
    (D : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, 0 < d → d ≤ D →
    ∀ E : Fin n → Fin n → Prop,
      (∀ x, ¬ E x x) →
      (∀ x y, E x y ↔ E y x) →
      (∀ x, (Finset.univ.filter (E x)).card = d) →
      (∀ x y, ∃ g : Equiv.Perm (Fin n), g x = y ∧
        ∀ u v, E (g u) (g v) ↔ E u v) →
    ∀ A : Subgroup (Equiv.Perm (Fin n)),
      (∀ g ∈ A, ∀ u v, E (g u) (g v) ↔ E u v) →
    ∀ J : ℕ, 1 ≤ J →
      (∀ a : A, (Finset.univ.image (fun b : A => b * a * b⁻¹)).card ≤ J) →
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun x y =>
      if E x y then 1 / (d : ℝ) else 0
    (∀ f : Fin n → ℝ, (∑ x, f x) = 0 →
      (∑ x, ∑ y, f x * P x y * f y) ≤ (1 - γ) * ∑ x, (f x)^2) →
    let size : Fin n → ℕ := fun z =>
      (Finset.univ.image (fun a : A => (a : Equiv.Perm (Fin n)) z)).card
    let H : ℝ := (∑ z, -Real.log ((size z : ℝ) / n)) / n
    ∀ t : ℝ, 0 < t → ∀ x : Fin n,
    let p : Fin n → ℝ := fun y =>
      ∑' k : ℕ, Real.exp (-t) * t^k / (k.factorial : ℝ) * (P^k) x y
    let m : ℝ := ∑ y, p y * (-Real.log (p y))
    (∑ y, p y * (-Real.log (p y) - m)^2) ≤
      C * (1 + t) * (1 + H + Real.log J) := by sorry
