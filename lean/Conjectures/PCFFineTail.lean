import Conjectures.PCFFineBlocks

/-! The initial conditions for a test and every block it meets hold
except for a probability exponentially small in the test size, up to
a cubic factor in Q. Neither constant depends on the graph. -/

namespace PCF
open Finset Real
noncomputable section

theorem fine_tail {R : ℕ} [NeZero R] {a α ε : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/100) (he : 0 < ε) (hea : ε ≤ α) (hc : α ≤ a^2/32) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧
    ∀ {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      [Fintype W] [Nonempty W] {N : V → Finset V} {A : V → Finset C}
      {I : Finset V} {B : V → Finset V} {Q : ℕ} {draw : V → W → Option C},
      FirstLaw A Q α draw → Simple N → (∀ x, (N x).card ≤ Q) → Blocks N A Q a I B →
      ∀ T : Finset V, T.card ≤ Q →
      prob (fun z : (V → W) × (V → Fin R) =>
        ¬ Fine N A I B (keep N (proposals draw z.1)) z.2 Q a α ε T) ≤
        d*(Q:ℝ)^3*exp (-c*T.card) := by
  have hb : α ≤ 1/8 := by nlinarith
  refine ⟨Fine.rate α ε R,Fine.rate_pos (he.trans_le hea) he,
    10*(4+2*(R:ℝ)),by positivity,?_⟩
  intro V C W _ _ _ _ _ _ N A I B Q draw h simple deg blocks T ht
  have h₁ := Fine.tested_fail (R:=R) h he hea hb hc simple deg I B T ht
  have h₂ := Fine.blocks_fail (R:=R) h he hea hb hc ha' simple deg blocks T ht
  refine (prob_mono ?_).trans ((Fine.fail_and h₁ h₂).trans ?_)
  · intro z bad ok
    obtain ⟨⟨test,inside,outside,covered,first,singles⟩,group⟩ := ok
    exact bad ⟨test,inside,outside,covered,first,singles,
      fun j hj hmeet => group j (mem_filter.mpr ⟨hj,hmeet⟩)⟩
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.pos
  have hp : 5+(Q:ℝ)+Q*(2+2*(Q:ℝ)) ≤ 10*(Q:ℝ)^2 := by nlinarith
  let P := Fine.price α ε R Q T.card
  calc
    _ = (5+(Q:ℝ)+Q*(2+2*(Q:ℝ)))*P := by unfold P; ring
    _ ≤ 10*(Q:ℝ)^2*P := mul_le_mul_of_nonneg_right hp Fine.price_nonneg
    _ = _ := by unfold P Fine.price; ring

end
end PCF
