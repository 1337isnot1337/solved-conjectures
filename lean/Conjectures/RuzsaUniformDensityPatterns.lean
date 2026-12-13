import Conjectures.RuzsaUniformDensityLabels
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Passing the two-scale construction to arbitrary cyclic groups. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset

variable {I F : Type*} [Fintype I] {N : ℕ} [NeZero N]

/-- A polynomial sampler with a free coefficient b and arbitrary target centers. -/
def sample (s : ℕ) (α : ℝ) (center : ZMod N → UnitAddCircle) (b : ZMod N) :
    Finset (ZMod N) :=
  univ.filter fun n => ‖ZMod.toAddCircle (b * n ^ s) - center n‖ < α / 2

def centers {J : ℕ} (H M : ℕ) (χ : ℤ → F) (h : Label H F → Fin J)
    (D : ℤ) (α : ℝ) (n : ZMod N) : UnitAddCircle :=
  ↑((h (label H M χ ((n.val : ℝ) / N)) : ℝ) / D + α / 2)

theorem label_cast (H M : ℕ) (χ : ℤ → F) (z : ℤ) :
    label H M χ (((z : ZMod N).val : ℝ) / N) = label H M χ ((z : ℝ) / N) := by
  have he := (ZMod.toAddCircle_apply (z : ZMod N)).symm.trans (ZMod.toAddCircle_intCast z)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨m, hm⟩ := he
  rw [zsmul_eq_mul, mul_one] at hm
  rw [show ((z : ZMod N).val : ℝ) / N = (z : ℝ) / N + m by linarith, label_periodic]

theorem verticalLift {J : ℕ} {D : ℤ} {α : ℝ} (w z : I → ℤ)
    (hz : (∑ i, w i * z i) = 0) (g : I → Fin J)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (h : ∀ i, ‖ZMod.toAddCircle (z i : ZMod N) -
      (↑((g i : ℝ) / D + α / 2) : UnitAddCircle)‖ < α / 2) :
    (∑ i, w i * (g i : ℤ)) = 0 := by
  let v (i : I) := Int.fract ((z i : ℝ) / N)
  let m (i : I) := round (v i - ((g i : ℝ) / D + α / 2))
  refine heightSum_zero w g hD hsize hsmall (fun i => v i - m i) ?_ ?_
  · intro i
    have hi := h i
    have hv : ZMod.toAddCircle (z i : ZMod N) = (v i : UnitAddCircle) := by
      rw [ZMod.toAddCircle_intCast, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(z i : ℝ) / N⌋, by rw [zsmul_eq_mul, mul_one]; unfold v; linarith [Int.fract_add_floor ((z i : ℝ)/N)]⟩
    rw [hv, ← AddCircle.coe_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one] at hi
    obtain ⟨hl,hu⟩ := abs_lt.mp hi
    unfold m
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨b, hb⟩ := verticalRelation w z hz N
    refine ⟨b - ∑ i, w i * m i, ?_⟩
    simp only [mul_sub, sum_sub_distrib, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    rw [← hb]

/-- Every copy of a pattern in a sampled set forces its step into a small
set independent of both the starting point and the polynomial coefficient. -/
theorem patternStep [Nonempty I] [DecidableEq F] {H M J s : ℕ} {D : ℤ} {α : ℝ}
    {a : I → ℤ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ H) (hinj : Function.Injective a)
    (hH : 1 ≤ H) {χ : ℤ → F} (hχ : Separates a M χ)
    (w : I → ℤ) (hw : ∀ i, w i ≠ 0)
    (hw' : ∀ n d : ℤ, (∑ i, w i * (n + a i * d) ^ s) = 0)
    (h : Label H F → Fin J) (hh : ∀ c : I → Label H F,
      (∑ i, w i * (h (c i) : ℤ)) = 0 → ∀ f, (∑ i with c i = f, w i) = 0)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (b n d : ZMod N)
    (hp : ∀ i, n + a i * d ∈ sample s α (centers H M χ h D α) b) :
    ∃ k : ℤ, (M : ℝ) * |H.factorial * (d.val / (N : ℝ)) - k| < 1 := by
  let x := n.val / (N : ℝ)
  let t := d.val / (N : ℝ)
  let u (i : I) : ℤ := n.val + a i * d.val
  let c (i : I) := label H M χ (x + a i*t)
  let z (i : I) : ℤ := b.val * u i ^ s
  have hz : (∑ i, w i * z i) = 0 := by
    simp only [z, u, mul_left_comm (w _) (b.val : ℤ), ← mul_sum, hw', mul_zero]
  apply smallStep hH ha hinj hχ x t
  apply noSingleton w hw c
  apply hh
  refine verticalLift (N := N) w z hz (fun i => h (c i)) hD hsize hsmall ?_
  intro i
  have eu : (u i : ZMod N) = n + a i*d := by simp [u]
  have ez : (z i : ZMod N) = b * (n + a i*d)^s := by simp [z, eu]
  have ec : c i = label H M χ (((n + a i * d : ZMod N).val : ℝ) / N) := by
    rw [← eu, label_cast]
    simp [c, u, x, t, add_div, mul_div_assoc]
  rw [ez, ec]
  exact (mem_filter.mp (hp i)).2

end Conjectures.Ruzsa
