import Conjectures.PathPairMainQuality
import Conjectures.PathPairMainLarge

/-! Combining the rounded product and the available concentration slack. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

theorem fit {ε : ℝ} (ps : 0 < σ) (small : σ ≤ 1/100) (he : 14*σ ≤ ε)
    (pd : 0 < δ) (sd : δ ≤ 1) (ht : 0 < t) (hk : 0 < κ)
    (cost : (1+3*σ)⁻¹*exp t ≤ 1-κ) : ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), (G.maxDegree:ℝ) ≤ (1+ε)*D n ∧
      ∀ (P : Type) [Fintype P] (x y : P → Fin n), Function.Injective (Sum.elim x y) →
        ∃ T : Finset P, (Fintype.card P:ℝ)-T.card ≤ 10*δ*n ∧
          Routes G (fun i : ↥T => x i) (fun i : ↥T => y i) := by
  filter_upwards [scales ps small pd sd (mul_pos ht hk),product ps small]
    with n choice factors
  obtain ⟨u,h⟩ := choice
  obtain ⟨b,r,J,Q,c⟩ := counts h
  obtain ⟨P₁,P₂⟩ := target_range h c
  obtain ⟨Q₁,Q₂⟩ := radix_range h c
  obtain ⟨d,m,q,hd,hm,hq,radix,height,low,high⟩ := factors _ _ P₁ P₂ Q₁ Q₂
  have bp := pb h c
  refine assemble he ht hk cost h c q hd hq ⟨hm,radix,height,?_,?_⟩
  · exact (div_le_iff₀' (by positivity)).mp low
  · unfold target at high
    rw [div_mul_eq_mul_div] at high
    linarith only [(le_div_iff₀' (by positivity : 0 < 2*(b:ℝ)^2)).mp high]

end
end PathPair.Tuning
