import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Replacing a `C¹` function near a compact set by a globally Lipschitz one
-/

open Filter Topology

namespace PisotRajchmanNormality

lemma exists_global {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) :
    ∃ (F : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ x y, |F x - F y| ≤ C * |x - y|) ∧
      ∀ x ∈ K, F x = f x ∧ HasDerivAt F (deriv f x) x := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    (Metric.isOpen_thickening (δ := δ / 2) (E := K)).isClosed_compl
    (Metric.isClosed_cthickening (δ := δ / 3) (E := K))
    (Set.disjoint_left.2 fun x h1 h2 =>
      h1 (Metric.cthickening_subset_thickening' (by positivity) (by linarith) K h2))
  have hts : tsupport χ ⊆ Metric.cthickening (δ / 2) K := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
    by_contra hn
    exact hx ((hχ0 x).1 fun h => hn (Metric.thickening_subset_cthickening _ _ h))
  have htc : HasCompactSupport χ := (hK.cthickening).of_isClosed_subset (isClosed_tsupport χ) hts
  have hF : ContDiff ℝ 1 fun x => χ x * f x := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · have hxU : x ∈ U := hδU (Metric.cthickening_mono (by linarith) K (hts hx))
      exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hxU))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  obtain ⟨C, hC⟩ := hF.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) htc.mul_right one_ne_zero
  refine ⟨fun x => χ x * f x, C, C.2, fun x y => ?_, fun x hx => ?_⟩
  · simpa [Real.dist_eq] using hC.dist_le_mul x y
  · have h1 : (fun x => χ x * f x) =ᶠ[𝓝 x] f := by
      filter_upwards [Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening (δ := δ / 3) (by positivity) K hx)] with y hy
      rw [(hχ1 y).1 (Metric.thickening_subset_cthickening _ _ hy), one_mul]
    refine ⟨h1.eq_of_nhds, ?_⟩
    exact ((hf.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt one_ne_zero).hasDerivAt
      |>.congr_of_eventuallyEq h1

end PisotRajchmanNormality
