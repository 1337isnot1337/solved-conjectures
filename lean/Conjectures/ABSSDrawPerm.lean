import Conjectures.ABSSDrawPermLaw

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mean_perm_upper (T : Finset V) (f : V → ℝ)
    {K μ ε : ℝ} (hk : 1 ≤ K) (ep : 0 < ε) (ek : ε ≤ 1)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ K) (mean : ∑ z, f z ≤ μ*Fintype.card V) :
    ((univ.filter (fun σ : Equiv.Perm V => (μ+ε)*T.card < ∑ x ∈ T, f (σ x))).card:ℝ) ≤
      exp (-ε^2*T.card/(8*K^2)) * Fintype.card (Equiv.Perm V) := by
  rw [uniform_count]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (permuted f).mean_upper (subset_univ T) ep (ek.trans hk) (fun _ _ _ _ => hf _) ?_
  intro σ _
  rw [Equiv.sum_comp σ f,card_univ]
  exact mean

theorem mean_perm_lower (T : Finset V) (f : V → ℝ)
    {K μ ε : ℝ} (hk : 1 ≤ K) (ep : 0 < ε) (ek : ε ≤ 1)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ K) (mean : μ*Fintype.card V ≤ ∑ z, f z) :
    ((univ.filter (fun σ : Equiv.Perm V => (∑ x ∈ T, f (σ x)) < (μ-ε)*T.card)).card:ℝ) ≤
      exp (-ε^2*T.card/(8*K^2)) * Fintype.card (Equiv.Perm V) := by
  rw [uniform_count]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (permuted f).mean_lower (subset_univ T) ep (ek.trans hk) (fun _ _ _ _ => hf _) ?_
  intro σ _
  rw [Equiv.sum_comp σ f,card_univ]
  exact mean

end
end ABSS.Draw
