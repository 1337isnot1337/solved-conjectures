import Mathlib

open Filter
open scoped Classical Topology

namespace Prove2MePoissonOrders

noncomputable def corr (γ : ℕ → ℝ) {j : ℕ} (a b : Fin j → ℝ) (N : ℕ) : ℝ :=
  ((Finset.univ.filter fun v : Fin (j+1) → Fin N =>
    Function.Injective v ∧ ∀ i : Fin j,
      γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc (a i) (b i)).card : ℝ) / N

def poisson (γ : ℕ → ℝ) (k : ℕ) : Prop :=
  StrictMono γ ∧ (∀ n, 0 ≤ γ n) ∧
    Tendsto (fun n : ℕ => γ n / (n+1 : ℝ)) atTop (𝓝 1) ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ∀ a b : Fin j → ℝ, (∀ i, a i ≤ b i) →
      Tendsto (corr γ a b) atTop (𝓝 (∏ i, (b i - a i)))

end Prove2MePoissonOrders
