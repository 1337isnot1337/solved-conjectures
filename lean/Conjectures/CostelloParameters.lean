import Conjectures.CostelloUnitBound

namespace Costello
open Finset
noncomputable section

theorem parameters {τ : ℝ} (ht : 0 < τ) (k : ℕ) :
    ∃ (δ ε c : ℝ) (N : ℕ), 0 < δ ∧ 0 < ε ∧ 0 < c ∧ Apart δ c ∧
      ∀ q : ℕ, N ≤ q → 2*error q k δ ε c ≤ τ := by
  let δ := τ / (16*((k:ℝ)+1))
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨c,hc,h⟩ := separation hd
  let ε := δ / (2*c⁻¹+1)
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (3/δ)
  refine ⟨δ,ε,c,N,hd,he,hc,h,fun q hq => ?_⟩
  have hh := hN.trans_le (show (N:ℝ) ≤ q by exact_mod_cast hq)
  have hp : (0:ℝ) < q := lt_trans (by positivity) hh
  have hq' : 3/(q:ℝ) < δ := (div_lt_iff₀ hp).mpr ((div_lt_iff₀' hd).mp hh)
  have heq : c⁻¹*(2*ε) + ε = δ := by
    rw [show c⁻¹*(2*ε) + ε = (2*c⁻¹+1)*ε by ring]
    exact mul_div_cancel₀ δ (by positivity)
  have hk : 16*((k:ℝ)+1)*δ = τ := mul_div_cancel₀ _ (by positivity)
  unfold error
  linarith [mul_le_mul_of_nonneg_left hq'.le (Nat.cast_nonneg k),
    congrArg (fun u : ℝ => (k:ℝ)*u) heq]

end
end Costello
