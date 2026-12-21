import Conjectures.OddEquationSample
import Conjectures.OddEquationRatio
import Conjectures.OddEquationRationalGain

namespace OddEquation
open Finset
noncomputable section

/-- Denominator and two-color numerator at their natural scale. The flag
requests the whole polynomial in the perturbation parameter. -/
structure Model (e : Law) (H : Steps) (allT : Prop) where
  mass : ℝ
  pos : 0 < mass
  κ : ℝ
  rational : Q κ
  good : 0 < κ
  le : κ ≤ 1
  C : ℝ
  nonneg : 0 ≤ C
  base : ∀ n, 1 ≤ n → Err n C (e.density n) mass
  improvement : ∀ n, 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 → t = 1 ∨ allT →
    Err n (C+C) (e.pair H t n) (2*(1-κ*t^e.d)*mass)

namespace Design
variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

theorem model {θ : B → ℝ} (hq : RationalVec θ) (hθ : ∀ b, |θ b| ≤ 1)
    (hb : (∑ u, |P.perturb θ u|) ≤ 1) (b : B) (hg : 0 < P.gain θ b) :
    Nonempty (Model (E b) (P.steps θ hq hb) (∀ c, (E b).d ≤ (E c).d)) := by
  obtain ⟨L,C,hL,hC,hbase,h⟩ := P.pair_rate θ hq hb b hθ
  have hs : scaled θ 1 = θ := funext fun _ => one_mul _
  have h0 : 0 ≤ 2*L*(P.total 0 b - P.gain θ b) := by
    apply Err.nonneg (C:=C+C) (fun n => (E b).pair_nonneg (P.steps θ hq hb)
      (by simp : |(1:ℝ)| ≤ 1) n)
    intro n hn
    simpa only [hs] using h n hn 1 (by simp)
  have hc : P.gain θ b ≤ P.total 0 b :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (by positivity))
  have ht := hg.trans_le hc
  refine ⟨⟨L*P.total 0 b,mul_pos hL ht,P.gain θ b / P.total 0 b,
    (P.rational_gain hq b).div (P.rational_total (fun _ => Q.zero) b),div_pos hg ht,
    (div_le_one ht).mpr hc,C,hC,hbase,?_⟩⟩
  intro n hn t ht' ha
  have he : P.gain (scaled θ t) b = t^(E b).d * P.gain θ b := by
    rcases ha with rfl|ha
    · rw [hs,one_pow,one_mul]
    · exact P.gain_homogeneous (fun c hc => ((ha c).not_gt hc).elim) t
  convert h n hn t ht' using 1
  rw [he]
  field_simp

end Design

end
end OddEquation
