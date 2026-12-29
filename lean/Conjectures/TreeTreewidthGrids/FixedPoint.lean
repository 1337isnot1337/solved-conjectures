import Conjectures.CompactPerfectSetSquare.SmoothFixedPoint
import Conjectures.TreeTreewidthGrids.Realization
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Contractible

/-!
# Fixed points in contractible complexes

* `exists_fixedPoint_of_continuous`: a bounded continuous map of a Euclidean space into itself has a
  fixed point.
* `isClosed_realization`: the realization of a finite complex is closed.
* `exists_retraction`: the realization of a contractible complex is a retract of the simplex on its
  vertices.
* `exists_fixedPoint_realization`: every continuous map of a contractible finite complex into itself has
  a fixed point. This replaces the Lefschetz fixed-point theorem in the proof of Lemma 1.
-/

namespace TreeTreewidthGrids

open scoped Classical unitInterval

/-- **Brouwer's theorem for bounded maps.** -/
theorem exists_fixedPoint_of_continuous {W : Type*} [Fintype W] {f : (W → ℝ) → W → ℝ}
    (hf : Continuous f) {R : ℝ} (hR : ∀ x, ‖f x‖ ≤ R) : ∃ x, f x = x := by
  let E := EuclideanSpace ℝ W
  let e : E ≃L[ℝ] (W → ℝ) := EuclideanSpace.equiv W ℝ
  let g : E → E := fun x => e.symm (f (e x))
  have hg : Continuous g := e.symm.continuous.comp (hf.comp e.continuous)
  have hgR : ∀ x, ‖g x‖ ≤ ‖(e.symm : (W → ℝ) →L[ℝ] E)‖ * R := fun x =>
    ((e.symm : (W → ℝ) →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hR _) (norm_nonneg _))
  suffices h : ∃ x, g x = x by
    obtain ⟨x, hx⟩ := h
    refine ⟨e x, ?_⟩
    have := congrArg e hx
    rwa [show e (g x) = f (e x) from e.apply_symm_apply _] at this
  by_contra! hne
  obtain ⟨G, hG, hG', -⟩ := hg.exists_contDiff_approx 1 (ε := fun x => min 1 ‖g x - x‖)
    (continuous_const.min (hg.sub continuous_id).norm)
    fun x => lt_min zero_lt_one (norm_pos_iff.2 (sub_ne_zero.2 (hne x)))
  obtain ⟨x, hx⟩ := CompactPerfectSetSquare.exists_fixedPoint_of_bounded hG
    (R := 1 + ‖(e.symm : (W → ℝ) →L[ℝ] E)‖ * R) fun x => by
      have h1 : ‖G x - g x‖ < 1 := by
        rw [← dist_eq_norm]; exact (hG' x).trans_le (min_le_left _ _)
      have h2 := norm_le_norm_sub_add (G x) (g x)
      linarith [hgR x]
  have h1 := (hG' x).trans_le (min_le_right _ _)
  rw [hx, dist_eq_norm, norm_sub_rev] at h1
  exact lt_irrefl _ h1

variable {W : Type*} [Fintype W]

omit [Fintype W] in
lemma isClosed_face (s : Finset W) : IsClosed {x : W → ℝ | ∀ v, v ∉ s → x v = 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const

lemma isClosed_realization (K : PreAbstractSimplicialComplex W) : IsClosed (realization K) := by
  have h : realization K = {x | ∀ v, 0 ≤ x v} ∩ ({x | ∑ v, x v = 1} ∩
      ⋃ s ∈ K.faces, {x : W → ℝ | ∀ v, v ∉ s → x v = 0}) := by
    ext x
    simp [realization]
  rw [h]
  refine .inter ?_ (.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  · exact (Set.toFinite _).isClosed_biUnion fun s _ => isClosed_face s

lemma isCompact_realization (K : PreAbstractSimplicialComplex W) : IsCompact (realization K) := by
  refine (isCompact_Icc (a := (0 : W → ℝ)) (b := 1)).of_isClosed_subset (isClosed_realization K) ?_
  rintro x ⟨h1, h2, -⟩
  refine ⟨h1, fun v => ?_⟩
  rw [Pi.one_apply, ← h2]
  exact Finset.single_le_sum (fun v _ => h1 v) (Finset.mem_univ v)

/-- The sum of the positive coordinates outside a set. -/
noncomputable def outside (s : Finset W) (x : W → ℝ) : ℝ := ∑ v ∈ sᶜ, max 0 (x v)

lemma continuous_outside (s : Finset W) : Continuous (outside s) := by
  unfold outside
  fun_prop

lemma outside_nonneg (s : Finset W) (x : W → ℝ) : 0 ≤ outside s x :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma le_outside {s : Finset W} {v : W} (hv : v ∉ s) (x : W → ℝ) : x v ≤ outside s x :=
  (le_max_right 0 (x v)).trans (Finset.single_le_sum (f := fun v => max 0 (x v))
    (fun _ _ => le_max_left _ _) (Finset.mem_compl.2 hv))

/-- **Contractible complexes are retracts.** -/
theorem exists_retraction {K : PreAbstractSimplicialComplex W} [ContractibleSpace (realization K)] :
    ∃ r : (W → ℝ) → realization K, Continuous r ∧ ∀ x : realization K, r x.1 = x := by
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic (realization K)
  obtain ⟨-, -, s₀, hs₀, -⟩ := y₀.2
  have hfin : (Set.toFinite K.faces).toFinset.Nonempty := ⟨s₀, by simpa using hs₀⟩
  -- the distance from the complex
  let θ : (W → ℝ) → ℝ := fun x => (Set.toFinite K.faces).toFinset.inf' hfin fun s => outside s x
  have hθ : Continuous θ := Continuous.finset_inf'_apply _ fun s _ => continuous_outside s
  have hθ0 : ∀ x ∈ realization K, θ x = 0 := by
    rintro x ⟨-, -, s, hs, h⟩
    refine le_antisymm ((Finset.inf'_le _ (by simpa using hs)).trans_eq ?_)
      (Finset.le_inf' _ _ fun s _ => outside_nonneg s x)
    exact Finset.sum_eq_zero fun v hv => by rw [h v (Finset.mem_compl.1 hv), max_self]
  let S : (W → ℝ) → ℝ := fun x => ∑ v, max 0 (x v - θ x)
  have hS : Continuous S := continuous_finsetSum _ fun v _ =>
    continuous_const.max ((continuous_apply v).sub hθ)
  have hS1 : ∀ x ∈ realization K, S x = 1 := by
    intro x hx
    rw [← hx.2.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hθ0 x hx, sub_zero, max_eq_right (hx.1 v)]
  have hmem : ∀ x, 0 < S x → (fun v => max 0 (x v - θ x) / S x) ∈ realization K := by
    intro x hx
    refine ⟨fun v => div_nonneg (le_max_left _ _) hx.le, ?_, ?_⟩
    · rw [← Finset.sum_div]; exact div_self hx.ne'
    · obtain ⟨s, hs, h⟩ := Finset.exists_mem_eq_inf' hfin fun s => outside s x
      refine ⟨s, by simpa using hs, fun v hv => ?_⟩
      have h1 : θ x = outside s x := h
      change max 0 (x v - θ x) / S x = 0
      rw [h1, max_eq_left (by linarith [le_outside hv x]), zero_div]
  let ρ : {x // 0 < S x} → realization K := fun x => ⟨_, hmem x.1 x.2⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact ((continuous_const.max ((continuous_apply v).sub hθ)).comp continuous_subtype_val).div
      (hS.comp continuous_subtype_val) fun x => x.2.ne'
  let τ : (W → ℝ) → I := fun x => Set.projIcc 0 1 zero_le_one (2 - 2 * S x)
  have hτ : Continuous τ := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul hS))
  let r : (W → ℝ) → realization K := fun x => if h : 0 < S x then H (τ x, ρ ⟨x, h⟩) else y₀
  have hr : ∀ x, S x < 1 / 2 → r x = y₀ := by
    intro x hx
    by_cases h : 0 < S x
    · have h1 : τ x = 1 := Set.projIcc_of_right_le _ (by linarith)
      change dite _ _ _ = _
      rw [dite_eq_left h, h1, H.apply_one]
      rfl
    · exact dite_eq_right h
  refine ⟨r, continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases h : 0 < S x
    · have h1 : IsOpen {x | 0 < S x} := isOpen_lt continuous_const hS
      refine ContinuousOn.continuousAt ?_ (h1.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (H.continuous.comp ((hτ.comp continuous_subtype_val).prodMk hρ)).congr fun x => ?_
      change H (τ x.1, ρ x) = if h : 0 < S x.1 then H (τ x.1, ρ ⟨x.1, h⟩) else y₀
      rw [dite_eq_left (show 0 < S x.1 from x.2)]
    · have h1 : {x | S x < 1 / 2} ∈ nhds x := (isOpen_lt hS continuous_const).mem_nhds
        (lt_of_le_of_lt (not_lt.1 h) (by norm_num))
      refine (continuousAt_const (y := y₀)).congr ?_
      filter_upwards [h1] with z hz
      exact (hr z hz).symm
  · have h1 := hS1 x.1 x.2
    have h2 : 0 < S x.1 := by rw [h1]; exact zero_lt_one
    have h3 : τ x.1 = 0 := Set.projIcc_of_le_left _ (by rw [h1]; norm_num)
    change dite _ _ _ = _
    rw [dite_eq_left h2, h3, H.apply_zero]
    refine Subtype.ext (funext fun v => ?_)
    change max 0 (x.1 v - θ x.1) / S x.1 = x.1 v
    rw [h1, hθ0 x.1 x.2, sub_zero, div_one, max_eq_right (x.2.1 v)]

/-- **Fixed points in contractible complexes.** -/
theorem exists_fixedPoint_realization {K : PreAbstractSimplicialComplex W}
    [ContractibleSpace (realization K)] {g : realization K → realization K} (hg : Continuous g) :
    ∃ x, g x = x := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction (K := K)
  obtain ⟨R, hR⟩ := (isCompact_realization K).isBounded.exists_norm_le
  obtain ⟨x, hx⟩ := exists_fixedPoint_of_continuous (f := fun x => (g (r x)).1)
    (continuous_subtype_val.comp (hg.comp hr)) (fun x => hR _ (g (r x)).2)
  refine ⟨r x, Subtype.ext ?_⟩
  have h1 : r x = g (r x) := by
    conv_lhs => rw [← hx]
    exact hr' _
  rw [← h1]

end TreeTreewidthGrids
