import Conjectures.JointWordProbeCharge

/-! Average the conditional comparison. Both costs left after
charging the gain are directly observable on finite samples. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} [NeZero m] {M : ℝ} {H : Reading (Fin k) m → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] (T : Trace ℕ A (ZMod m))

def penalty (M : ℝ) (k n L : ℕ) : SlotTest ℕ (ZMod m) :=
  combine (2 * M) (4 * M * n) (draw (fewTest k n)) (draw (missTest L))

omit [NeZero m] in
theorem penalty_value (M : ℝ) (k n L : ℕ) {x : ℕ → ℝ} (hx : GoodMass x)
    (v : ℕ → ZMod m) : penalty M k n L (x,v) = sampleMean x (sampleCost (n := n) M k L x) := by
  unfold penalty combine
  rw [draw_miss L hx]
  let F := fun w : Fin n → ℕ => ticket (Few k (relationOf w))
  have hf (w) : |F w| ≤ 1 := ticket_abs _
  have ht := weight_linear (sample_weight hx n) hf (missTotal_abs hx L) (2 * M) (4 * M)
  change 2 * M * sampleMean x F + 4 * M * n * rare L x = _
  rw [mul_assoc (4 * M),← miss_total hx L n]
  exact ht.symm

omit [NeZero m] in
theorem trace_penalty (M : ℝ) (k n L : ℕ) :
    T.eval (penalty M k n L) = sampleMean T.x (sampleCost (n := n) M k L T.x) := by
  have hx : GoodMass T.x := ⟨T.nonneg,T.total⟩
  simp only [Trace.eval,penalty_value M k n L hx,mean_const]

omit [Nonempty A] in
theorem trace_error (hH : ∀ w, |H w| ≤ M) :
    T.eval (draw (contrast H)) = sampleMean T.x (probeError T H) := by
  have hx : GoodMass T.x := ⟨T.nonneg,T.total⟩
  let F (a : A) (r : Fin k → ℕ) := contrast H (relationOf r,T.X a ∘ r)
  have hf (a r) : |F a r| ≤ 2 * M := contrast_bound hH _
  exact mean_weight (sample_weight hx k) hf

theorem trace_charge (hH : ∀ w, |H w| ≤ M) (hM : 0 ≤ M) (hkn : k ≤ n) (L : ℕ) :
    |T.eval (draw (contrast H))| - T.eval (penalty M k n L) ≤
      smallCost M (cutoff L) T.seed + gainRate M L * meanGain T.x T.S := by
  have hx : GoodMass T.x := ⟨T.nonneg,T.total⟩
  obtain ⟨f,hf⟩ := trim_sample hkn
  rw [trace_penalty,trace_error T hH,← hf _ hx _ _ (probe_bound T hH),sub_le_iff_le_add']
  exact weight_abs_le (sample_weight hx n) (fun w => probe_bound T hH (w ∘ f))
    (sampleCost_bound hx hM k L) (probe_charge T hH hM L f)

end
end FerayNonpower.Joint
