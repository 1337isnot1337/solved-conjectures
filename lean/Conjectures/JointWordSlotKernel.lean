import Conjectures.JointWordPlay

/-! Integrate the comparison over the independent split fraction, then
sum over the countable law of the two hits. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P G : Type} [Fintype G] [AddCommGroup G]
    (e : Option P ≃ P)

def slotTerm (F : SlotTest P G) (z : SlotState P G) (p : P × P) :=
  z.1 p.1 * z.1 p.2 * ∫ u, afterPlay e p F z u ∂unitUniform

def slotKernel (F : SlotTest P G) (z : SlotState P G) := ∑' p, slotTerm e F z p

def AdmissibleTest (F : SlotTest P G) :=
  ∀ z : SlotState P G, GoodMass z.1 →
    (∀ p, Integrable (afterPlay e p F z) unitUniform) ∧ Summable (slotTerm e F z)

variable {Ω : Type} [Fintype Ω] (T : Trace P Ω G)
    {F : SlotTest P G} {b : ℝ → ℝ} {C : ℝ}

theorem Trace.integrate_after (ha : AdmissibleTest e F) (p : P × P) :
    Integrable (fun u => T.eval fun z => afterPlay e p F z u) unitUniform ∧
    T.eval (fun z => slotTerm e F z p) =
      T.x p.1 * T.x p.2 * ∫ u, T.eval (fun z => afterPlay e p F z u) ∂unitUniform := by
  have hi (w : Ω) (_ : w ∈ univ) :
      Integrable (afterPlay e p F (T.x,T.X w)) unitUniform :=
    (ha _ ⟨T.nonneg,T.total⟩).1 p
  constructor
  · exact (integrable_finsetSum _ hi).div_const _
  simp only [Trace.eval,slotTerm,mean_smul]
  simp only [uniformMean,integral_div,integral_finsetSum _ hi]

theorem Trace.eval_kernel (ha : AdmissibleTest e F) :
    HasSum (fun p => T.eval fun z => slotTerm e F z p) (T.eval (slotKernel e F)) := by
  have hh (w : Ω) (_ : w ∈ univ) : HasSum (slotTerm e F (T.x,T.X w))
      (slotKernel e F (T.x,T.X w)) := (ha _ ⟨T.nonneg,T.total⟩).2.hasSum
  exact (hasSum_sum hh).div_const _

theorem prob_pairs {x : P → ℝ} (hx : GoodMass x) :
    HasSum (fun p : P × P => x p.1 * x p.2) 1 := by
  have hs := hx.2.summable.mul_of_nonneg hx.2.summable hx.1 hx.1
  have hh := hs.hasSum
  rw [hs.tsum_prod] at hh
  simpa only [tsum_mul_left,hx.2.tsum_eq,mul_one] using hh

theorem PotentialBound.kernel [Nonempty Ω] (h : PotentialBound F b C) (ha : AdmissibleTest e F) :
    T.eval (slotKernel e F) ≤ b T.seed + C * (1 - T.mass) - C * meanGain T.x T.S := by
  have hsum := ((prob_pairs ⟨T.nonneg,T.total⟩).mul_right
    (b T.seed + C * (1 - T.mass))).sub
    ((flow_summable T.S T.nonneg T.total).hasSum.mul_left C)
  rw [one_mul] at hsum
  refine hasSum_le (fun p => ?_) (T.eval_kernel e ha) hsum
  obtain ⟨hi,he⟩ := T.integrate_after e ha p
  rw [he]
  let D := b T.seed + C * (1 - (T.mass + gain T.x T.S p.1 p.2))
  have hu : (∫ u, T.eval (fun z => afterPlay e p F z u) ∂unitUniform) ≤ D := by
    have hh : ∀ᵐ u ∂unitUniform, T.eval (fun z => afterPlay e p F z u) ≤ D := by
      filter_upwards [unit_interval] with u hu
      exact h.after e p T (Set.Ico_subset_Icc_self hu)
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae hi (integrable_const D) hh
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (T.nonneg _) (T.nonneg _))).trans_eq ?_
  unfold D flow
  ring

end
end FerayNonpower.Joint
