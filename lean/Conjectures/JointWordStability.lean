import Conjectures.JointWordSeparation
import Conjectures.NonpowerWordStability

/-! For a fixed family of signed phases, the target entropy excess and
projection errors control total variation uniformly over all row laws.
Only one side of each generator is charged in the count. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {I A C : Type*} [Fintype I] [Fintype C]

/-- The comparison product uses the marginal of each individual position. -/
def distance (p : (I → C) → ℝ) : ℝ :=
  (∑ x, |p x - ∏ i, cylinder p x {i}|) / 2

theorem continuous_distance : Continuous (distance (I := I) (C := C)) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact ((continuous_apply x).sub (continuous_finsetProd _ fun i _ =>
    continuous_cylinder x {i})).abs

namespace Circuits

variable (c : Circuits I A)

/-- All partial patterns in each pair of lists agree up to δ. -/
def Near (r : A → I → Equiv.Perm C) (p : (I → C) → ℝ) (δ : ℝ) : Prop :=
  ∀ a x s, s ⊆ c.port a →
    |cylinder p x s - cylinder p (carry (c.move a) (r a) x) (s.map (c.move a).toEmbedding)| ≤ δ

variable [Fintype A]

/-- The side marked true is the generator's target. -/
def excess (target : A → Bool) (p : (I → C) → ℝ) : ℝ :=
  (∑ a, if target a then projectedEntropy p (c.port a) else 0) - projectedEntropy p univ

variable {c} {target : A → Bool} {r : A → I → Equiv.Perm C}

theorem entropy_sum {p : (I → C) → ℝ} (x : I → C)
    (ht : ∀ a, target (c.flip a) = !target a)
    (hm : ∀ a, Paired p (c.port a) (c.move a) (r a)) :
    ∑ a, projectedEntropy p (c.port a) =
      2 * ∑ a, if target a then projectedEntropy p (c.port a) else 0 := by
  let F := fun a => if target a then projectedEntropy p (c.port a) else 0
  let flip : Equiv.Perm A := ⟨c.flip,c.flip,c.invol,c.invol⟩
  have he : ∑ a, F (c.flip a) = ∑ a, F a := Equiv.sum_comp flip F
  change _ = 2 * ∑ a, F a
  rw [two_mul, ← he] -- decompose into the two orientations
  conv_rhs => lhs; rw [he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have hh := (hm a).entropy x
  rw [c.move_port] at hh
  unfold F
  rw [ht,← hh]
  cases target a <;> simp

variable [Nonempty C]

theorem continuous_excess (c : Circuits I A) (target : A → Bool) :
    Continuous (c.excess target (C := C)) := by
  apply Continuous.sub _ (continuous_projectedEntropy _)
  apply continuous_finsetSum
  intro a _
  split
  · exact continuous_projectedEntropy _
  · exact continuous_const

/-- A single positive threshold works for every law of the phase row, even
when some colors have zero mass. It depends only on the fixed data and ε. -/
theorem stability (hc : c.DistinctTraces) (ht : ∀ a, target (c.flip a) = !target a)
    (r : A → I → Equiv.Perm C) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : (I → C) → ℝ, totalMass p = 1 → (∀ x, 0 ≤ p x) →
      c.excess target p ≤ δ → c.Near r p δ → distance p < ε := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have htend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (n) : 0 < t n := one_div_pos.mpr (by positivity)
  by_contra! hb
  choose u hmass hn hu hm hd using fun n => hb (t n) (hpos n)
  obtain ⟨p,hp,φ,hφ,hconv⟩ := isCompact_Icc.tendsto_subseq (fun n => mass_box (hmass n) (hn n))
  have ht' := htend.comp hφ.tendsto_atTop
  have hmass' : totalMass p = 1 := by
    apply tendsto_nhds_unique ((continuous_totalMass.tendsto p).comp hconv)
    simpa only [Function.comp_def, hmass] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  have hm' (a : A) : Paired p (c.port a) (c.move a) (r a) := by
    intro x s hs
    have hcont := ((continuous_cylinder x s).sub
      (continuous_cylinder (carry (c.move a) (r a) x) (s.map (c.move a).toEmbedding))).abs
    have hh := le_of_tendsto_of_tendsto' ((hcont.tendsto p).comp hconv) ht'
      (fun n => hm (φ n) a x s hs)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  have hu' : c.excess target p ≤ 0 := le_of_tendsto_of_tendsto'
    (((continuous_excess c target).tendsto p).comp hconv) ht' (fun n => hu (φ n))
  have bound : ∑ a, projectedEntropy p (c.port a) ≤ 2 * projectedEntropy p univ := by
    rw [entropy_sum (fun _ => Classical.arbitrary C) ht hm']
    exact mul_le_mul_of_nonneg_left (sub_nonpos.mp hu') (by norm_num)
  have hd' : ε ≤ distance p :=
    ge_of_tendsto' ((continuous_distance.tendsto p).comp hconv) (fun n => hd (φ n))
  have zero : distance p = 0 := by
    unfold distance
    rw [sum_eq_zero, zero_div]
    intro x _
    rw [phase_product hmass' (fun x => hp.1 x) hc hm' bound x, sub_self, abs_zero]
  exact he.not_ge (hd'.trans_eq zero)

end Circuits

end
end FerayNonpower.Joint
