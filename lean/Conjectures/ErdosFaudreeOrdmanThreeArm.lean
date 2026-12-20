import Conjectures.ErdosFaudreeOrdmanThreeGain

/-! Averaging with prescribed group sizes gives a charge for any
two disjoint groups in a clique, even in the presence of other types. -/

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
  {s : Finset I} {u v z : I → ℝ}

theorem mixed (h : Dual S Y) (cl : Clique S s) (hu : Law s u) (hv : Law s v) :
    Two.Arm (-bilinear u Y u) (-bilinear v Y v) (bilinear u Y v) := by
  intro a b
  have e := (((start h cl).repeat h.sym hu a).repeat h.sym hv b).empty
  have zero (x : I → ℝ) : bilinear x Y 0 = 0 := by simp [bilinear]
  rw [zero,zero_add,zero_add,bscale',transpose h.sym v u] at e
  linarith only [e]

theorem charge (h : Dual S Y) (cl : Clique S s) (hu : On s u) (hv : On s v) (hz : On s z) :
    bilinear (u+v+z) Y (u+v+z) +
      24/31 * (2*bilinear u Y v - (∑ i, u i)*(∑ i, v i)) ≤ 0 := by
  have total : On s (u+v+z) := by
    refine ⟨fun i => add_nonneg (add_nonneg (hu.nn i) (hv.nn i)) (hz.nn i),?_⟩
    intro i hi
    by_contra hn
    simp only [Pi.add_apply] at hi
    linarith [le_of_not_gt (mt (hu.mem i) hn),le_of_not_gt (mt (hv.mem i) hn),
      le_of_not_gt (mt (hz.mem i) hn)]
  by_cases lo : 2*bilinear u Y v ≤ (∑ i, u i)*(∑ i, v i)
  · linarith [total.nonpos h cl]
  have ux : 0 < ∑ i, u i := by
    rcases hu.total.eq_or_lt with e|e
    · have eu := hu.recover
      rw [← e,zero_smul] at eu
      simp [← eu,bilinear] at lo
    exact e
  have vx : 0 < ∑ i, v i := by
    rcases hv.total.eq_or_lt with e|e
    · have ev := hv.recover
      rw [← e,zero_smul] at ev
      simp [← ev,bilinear] at lo
    exact e
  have us : Law s (Matching.norm u) := by
    rcases hu.norm_law with huv|huv
    · exact huv
    have eu := hu.recover
    rw [huv,smul_zero] at eu
    simp [← eu] at ux
  have vs : Law s (Matching.norm v) := by
    rcases hv.norm_law with hvv|hvv
    · exact hvv
    have ev := hv.recover
    rw [hvv,smul_zero] at ev
    simp [← ev] at vx
  have p : (∑ i, u i)*((∑ i, v i)*bilinear (Matching.norm u) Y (Matching.norm v)) =
      bilinear u Y v := by rw [← bscale',← bscale,hu.recover,hv.recover]
  have hi : 1/2 ≤ bilinear (Matching.norm u) Y (Matching.norm v) := by
    apply le_of_mul_le_mul_left _ (mul_pos ux vx)
    linarith only [p,lo]
  obtain ⟨r,hr,paid⟩ := earn (mixed h cl us vs) hi ux vx
  have f := ((((realized_zero h cl).group h.sym hu hr.le).group h.sym hv hr.le).free
    h cl hz hr.le)
  have e := Valid.empty f
  rw [zero_add,← smul_add,← smul_add,bscale,bscale'] at e
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [e,paid,congrArg (fun w : ℝ => r^2*w) p]

end
end ErdosFaudreeOrdmanRectangle.Three
