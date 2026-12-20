import Conjectures.JointWordChance

/-! Evaluate finite marked samples on a countable array. Only the
equality relation of the sampled indices and their marks are observed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

def recordDraw (z : SlotState P (ZMod m)) (r : Fin k → P) : Reading (Fin k) m :=
  (fun i j => r i = r j,z.2 ∘ r)

def contribution (H : Reading (Fin k) m → ℝ) (z : SlotState P (ZMod m)) (r : Fin k → P) :=
  chance z.1 r * H (recordDraw z r)

def draw (H : Reading (Fin k) m → ℝ) (z : SlotState P (ZMod m)) :=
  ∑' r, contribution H z r

variable {H : Reading (Fin k) m → ℝ} {M : ℝ}

theorem contribution_bound (hH : ∀ a, |H a| ≤ M) (z : SlotState P (ZMod m))
    (hz : GoodMass z.1) (r : Fin k → P) :
    |contribution H z r| ≤ chance z.1 r * M := by
  rw [contribution,abs_mul,abs_of_nonneg (chance_nonneg hz r)]
  exact mul_le_mul_of_nonneg_left (hH _) (chance_nonneg hz r)

theorem draw_sum (hH : ∀ a, |H a| ≤ M) (z : SlotState P (ZMod m)) (hz : GoodMass z.1) :
    HasSum (contribution H z) (draw H z) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((chance_total hz k).summable.mul_right M)
  intro r
  rw [Real.norm_eq_abs]
  exact contribution_bound hH _ hz r

theorem draw_regular [Countable P] [NeZero m] (hM : 0 ≤ M) (hH : ∀ a, |H a| ≤ M) :
    RegularSlot (P := P) (draw H) M := by
  refine ⟨?_,hM,?_⟩
  · unfold draw
    apply Measurable.tsum
    intro r
    have hm : Measurable (fun z : SlotState P (ZMod m) => z.2 ∘ r) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp measurable_snd
    have hh : Measurable (fun a : Fin k → ZMod m => H (fun i j => r i = r j,a)) :=
      measurable_of_countable _
    exact (Finset.measurable_fun_prod _ fun i _ =>
      (measurable_pi_apply (r i)).comp measurable_fst).mul (hh.comp hm)
  intro z hz
  have hs := draw_sum hH z hz
  have hu := (chance_total hz k).mul_right M
  rw [one_mul] at hu
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hasSum_le ?_ hs.summable.norm.hasSum hu)
  intro r
  rw [Real.norm_eq_abs]
  exact contribution_bound hH _ hz r

theorem draw_symmetric (H : Reading (Fin k) m → ℝ) : SymmetricSlots (P := P) (draw H) := by
  intro σ z
  let e := (Equiv.refl (Fin k)).arrowCongr σ
  refine Eq.trans ?_ (e.tsum_eq (contribution H z))
  refine tsum_congr fun r => ?_
  have hr : recordDraw (rearrange σ z) r = recordDraw z (e r) := by
    refine Prod.ext ?_ rfl
    funext i j
    exact propext (σ.injective.eq_iff.symm)
  rw [contribution,contribution,hr]
  rfl


end
end FerayNonpower.Joint
