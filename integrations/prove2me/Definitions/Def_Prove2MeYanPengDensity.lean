import Mathlib

open scoped Classical

namespace Prove2MeYanPengDensity

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def uniform {n : ℕ} (r : ℕ) (H : Edges n) : Prop :=
  ∀ e ∈ H, e.card = r

def values {t : ℕ} (r : ℕ) (F : Edges t) : Set ℝ :=
  {v | ∃ (n : ℕ) (H : Edges n) (p : Fin n → ℝ),
    uniform r H ∧ (¬ ∃ f : Fin t ↪ Fin n, ∀ e ∈ F, e.map f ∈ H) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    v = (r.factorial : ℝ) * ∑ e ∈ H, ∏ i ∈ e, p i}

end Prove2MeYanPengDensity
