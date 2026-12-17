import Conjectures.JointWordTinyProbe

/-! If a tuple sees sufficiently many distinct slots, all in the
cluster, a centered test on its shorter subsample has zero mean.
Charge the other cases to three nonnegative terms. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} [NeZero m] {M : ℝ} {H : Reading (Fin k) m → ℝ}
variable {A : Type} [Fintype A] [Nonempty A] (T : Trace ℕ A (ZMod m))

def gainRate (M : ℝ) (L : ℕ) := 2 * M / (cutoff L * (cutoff L)^2)

theorem gainRate_nonneg (hM : 0 ≤ M) (L : ℕ) : 0 ≤ gainRate M L :=
  div_nonneg (by positivity) (mul_nonneg (cutoff_pos L).le (sq_nonneg _))

def probeError (H : Reading (Fin k) m → ℝ) (r : Fin k → ℕ) :=
  uniformMean fun a => contrast H (relationOf r,T.X a ∘ r)

theorem probe_bound (hH : ∀ w, |H w| ≤ M) (r : Fin k → ℕ) :
    |probeError T H r| ≤ 2 * M := mean_bound fun _ => contrast_bound hH _

theorem probe_charge (hH : ∀ w, |H w| ≤ M) (hM : 0 ≤ M) (L : ℕ)
    (f : Fin k → Fin n) (w : Fin n → ℕ) :
    |probeError T H (w ∘ f)| ≤ sampleCost M k L T.x w +
      (smallCost M (cutoff L) T.seed + gainRate M L * meanGain T.x T.S) := by
  have hx : GoodMass T.x := ⟨T.nonneg,T.total⟩
  have ha : 0 ≤ 2 * M * ticket (Few k (relationOf w)) :=
    mul_nonneg (by positivity) (ticket_range _).1
  have hb : 0 ≤ 4 * M * missTotal L T.x w :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => (miss_range hx _ L).1)
  have hc := (small_range hM (cutoff L) T.seed).1
  have hd : 0 ≤ gainRate M L * meanGain T.x T.S :=
    mul_nonneg (gainRate_nonneg hM L) (tsum_nonneg (flow_nonneg T.S hx.1 hx.2))
  have he := probe_bound T hH (w ∘ f)
  unfold sampleCost
  by_cases hf : Few k (relationOf w)
  · rw [ticket,ite_eq_left hf,mul_one]
    exact he.trans ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right (add_nonneg hc hd)))
  by_cases ht : ∃ i, T.x (w i) < cutoff L
  · have hi := mul_le_mul_of_nonneg_left (tiny_probe hx L ht) hM
    linarith only [he,hi,ha,hc,hd]
  by_cases hs : T.seed < cutoff L
  · rw [smallCost,show ticket (T.seed < cutoff L) = 1 from ite_eq_left hs,mul_one]
    linarith only [ha,hb,hd,he]
  by_cases hu : ∃ i ∉ T.S, cutoff L ≤ T.x i
  · have hp := cutoff_pos L
    have hg := outside_cost T.S hx.1 hx.2 hp.le hp.le ((le_of_not_gt hs).trans T.captured)
    rw [ticket,ite_eq_left hu,mul_one] at hg
    have hq := mul_le_mul_of_nonneg_left hg (gainRate_nonneg hM L)
    rw [gainRate,div_mul_cancel₀ _ (by positivity)] at hq
    exact (he.trans hq).trans
      ((le_add_of_nonneg_left hc).trans (le_add_of_nonneg_left (add_nonneg ha hb)))
  have hall (i) : w i ∈ T.S := by
    by_contra hn
    exact hu ⟨w i,hn,le_of_not_gt (fun hv => ht ⟨i,hv⟩)⟩
  obtain ⟨i,hi⟩ := spare_slot hf f
  rw [probeError,free_sample T.cluster (r := w ∘ f) (fun j => hall (f j)) ⟨_,hall i,hi⟩,
    abs_zero]
  exact add_nonneg (add_nonneg ha hb) (add_nonneg hc hd)

end
end FerayNonpower.Joint
