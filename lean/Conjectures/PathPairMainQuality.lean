import Conjectures.PathPairMainNet
import Conjectures.PathPairMainResult

/-! Apply the finite routing theorem with the chosen parameters. -/

namespace PathPair.Tuning
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
variable {n b r Q J d m W : ℕ} {u σ δ t κ : ℝ}

theorem enough (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ)
    (g : Net n b Q d m W σ) :
    Price.Enough δ r (b^2) J n ((2*b+d+1)*W) (b*W) (b*W) :=
  ⟨h.loss,h.unit,by exact_mod_cast h.pu.trans_le (list_min h c),row h c,union_cap h c g,
    mean h c g,mean h c g,trim h c g,trim h c g⟩

theorem assemble {ε : ℝ} (he : 14*σ ≤ ε) (ht : 0 < t) (hk : 0 < κ)
    (cost : (1+3*σ)⁻¹*exp t ≤ 1-κ)
    (h : Scale n u σ δ t κ) (c : Counts n b r J Q u σ)
    (q : Fin d → ℕ) (hd : 0 < d) (hq : ∀ i, m ≤ q i ∧ q i ≤ Q)
    (g : Net n b Q d m (Fintype.card (Word q)) σ) :
    ∃ G : SimpleGraph (Fin n), (G.maxDegree:ℝ) ≤ (1+ε)*D n ∧
      ∀ (P : Type) [Fintype P] (x y : P → Fin n), Function.Injective (Sum.elim x y) →
        ∃ T : Finset P, (Fintype.card P:ℝ)-T.card ≤ 10*δ*n ∧
          Routes G (fun i : ↥T => x i) (fun i : ↥T => y i) := by
  have ps := h.slack
  have size : (n:ℝ) ≤ 2*(1+3*σ)⁻¹*b^2*Fintype.card (Word q) := by
    have le := (le_div_iff₀' (by positivity : 0 < 1+3*σ)).mpr g.size
    exact le.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hb : 0 < b := by exact_mod_cast pb h c
  obtain ⟨G,cap,hG⟩ := main (V:=Fin n) q hd hb g.mult hq
    (by rw [Fintype.card_fin]; exact room h c g)
    (by rw [Fintype.card_fin]; exact enough h c g) ht hk cost
    (by rw [Fintype.card_fin]; exact size)
  refine ⟨G,?_,?_⟩
  · have raw : (G.maxDegree:ℝ) ≤ 2*b*(Q:ℝ)+2*r+2*J := by exact_mod_cast cap
    exact (raw.trans (degree h c)).trans
      (mul_le_mul_of_nonneg_right (by linarith) h.pD.le)
  intro P _ x y inj
  obtain ⟨T,total,route⟩ := hG P x y inj
  rw [Fintype.card_fin] at total
  exact ⟨T,total.trans (error h c g),route⟩

end
end PathPair.Tuning
