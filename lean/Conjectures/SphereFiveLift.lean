import Conjectures.SphereFiveTopology
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Circle-valued maps on a sphere lift to the line
-/

open Set Topology Metric Module

namespace SphereFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lift away from one point. -/
theorem lift_punctured (c : C(sphere (0 : E) 1, Circle)) (v : sphere (0 : E) 1) :
    ∃ F : sphere (0 : E) 1 → ℝ, ContinuousOn F {v}ᶜ ∧ ∀ x ≠ v, Circle.exp (F x) = c x := by
  have hv : ‖(v : E)‖ = 1 := by simp
  let e := stereographic hv
  have he : e.source = {v}ᶜ := by rw [stereographic_source]
  have hs : Continuous e.symm := by
    rw [← continuousOn_univ, ← stereographic_target hv]; exact e.continuousOn_symm
  let c' : C((ℝ ∙ (v : E))ᗮ, Circle) := c.comp ⟨e.symm, hs⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Circle.exp r = c' 0 := Circle.exp_surjective _
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c' 0 r hr
  refine ⟨F ∘ e, F.continuous.comp_continuousOn (he ▸ e.continuousOn), fun x hx => ?_⟩
  have h1 := congrFun hF (e x)
  have h2 : e.symm (e x) = x := e.left_inv (by rw [he]; exact hx)
  simp only [Function.comp_apply] at h1 ⊢
  rw [h1]
  change c (e.symm (e x)) = c x
  rw [h2]

theorem connected_twice_punctured (hE : 2 < finrank ℝ E) (v w : sphere (0 : E) 1) :
    IsPreconnected ({v}ᶜ ∩ {w}ᶜ : Set (sphere (0 : E) 1)) := by
  have hf : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hv : ‖(v : E)‖ = 1 := by simp
  let e := stereographic hv
  have he : e.source = {v}ᶜ := by rw [stereographic_source]
  have hs : Continuous e.symm := by
    rw [← continuousOn_univ, ← stereographic_target hv]; exact e.continuousOn_symm
  have hd : 1 < Module.rank ℝ (ℝ ∙ (v : E))ᗮ := by
    have h0 : (v : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    have : Fact (finrank ℝ E = (finrank ℝ E-1)+1) := ⟨by omega⟩
    have h1 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := finrank ℝ E-1) h0
    rw [← finrank_eq_rank, h1]
    exact_mod_cast (by omega : 1 < finrank ℝ E-1)
  have h1 := (isPathConnected_compl_singleton_of_one_lt_rank hd (e w)).isConnected.isPreconnected
  have h2 := h1.image e.symm hs.continuousOn
  by_cases hwv : w = v
  · -- then the second puncture is the first one
    subst hwv
    rw [inter_self]
    have h3 : ({w}ᶜ : Set (sphere (0 : E) 1)) = e.symm '' univ := by
      rw [← stereographic_target hv, e.symm_image_target_eq_source, he]
    rw [h3]; exact isPreconnected_univ.image _ hs.continuousOn
  · convert h2 using 1
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : x ∈ e.source := by rw [he]; exact h3
      refine ⟨e x, fun h6 => h4 ?_, e.left_inv h5⟩
      exact e.injOn h5 (by rw [he]; exact hwv) h6
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ e.target := by rw [stereographic_target]; exact mem_univ y
      refine ⟨he ▸ e.map_target hy', fun h6 => hy ?_⟩
      have : e.symm y = w := h6
      rw [mem_singleton_iff, ← this, e.right_inv hy']

/-- Every continuous map from a sphere of dimension at least two to the circle lifts. -/
theorem lifts_sphere (hE : 2 < finrank ℝ E) : Lifts (sphere (0 : E) 1) := by
  classical
  intro c
  have hf : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  let v : sphere (0 : E) 1 := ⟨u, hu⟩
  have hvw : -v ≠ v := by
    intro h
    have h1 : -u = u := congrArg Subtype.val h
    have h2 : u = 0 := by
      have h3 : (2:ℝ) • u = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel u
      exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
    rw [h2] at hu; simp at hu
  obtain ⟨F, F1, F2⟩ := lift_punctured c v
  obtain ⟨F', F'1, F'2⟩ := lift_punctured c (-v)
  have hpi : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hZ : ∀ x ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)), ∃ n : ℤ,
      (F x-F' x)/(2*Real.pi) = n := by
    rintro x ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp ((F2 x h1).trans (F'2 x h2).symm)
    exact ⟨n, by rw [hn]; field_simp; ring⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ∀ x ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)),
      (F x-F' x)/(2*Real.pi) = a := by
    rcases ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨0, fun x hx => absurd hx (h ▸ notMem_empty x)⟩
    · obtain ⟨a, ha⟩ := hZ x hx
      have hc : ContinuousOn (fun x => (F x-F' x)/(2*Real.pi)) ({v}ᶜ ∩ {-v}ᶜ) :=
        ((F1.mono inter_subset_left).sub (F'1.mono inter_subset_right)).div_const _
      exact ⟨a, fun y hy => (int_const (connected_twice_punctured hE v (-v)) hc hZ hy hx).trans ha⟩
  have hF' : ∀ x ∈ ({v}ᶜ ∩ {-v}ᶜ : Set (sphere (0 : E) 1)), F x = F' x+a*(2*Real.pi) := by
    intro x hx
    have := ha x hx
    rw [div_eq_iff hpi] at this; linarith
  let Φ : sphere (0 : E) 1 → ℝ := fun x => if x = v then F' x+a*(2*Real.pi) else F x
  have e1 : EqOn Φ F {v}ᶜ := fun x (hx : x ≠ v) => by simp only [Φ, hx, ite_false]
  have e2 : EqOn Φ (fun x => F' x+a*(2*Real.pi)) {-v}ᶜ := by
    intro x (hx : x ≠ -v)
    by_cases h : x = v
    · simp only [Φ, h, ite_true]
    · simp only [Φ, h, ite_false]; exact hF' x ⟨h, hx⟩
  have hΦ : Continuous Φ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x = v
    · have hx : x ≠ -v := by rw [h]; exact hvw.symm
      exact ((F'1.add continuousOn_const).congr e2).continuousAt
        (isOpen_compl_singleton.mem_nhds hx)
    · exact (F1.congr e1).continuousAt (isOpen_compl_singleton.mem_nhds h)
  refine ⟨⟨Φ, hΦ⟩, fun x => ?_⟩
  by_cases h : x = v
  · have hx : x ≠ -v := by rw [h]; exact hvw.symm
    change Circle.exp (Φ x) = c x
    rw [e2 hx, ← F'2 x hx]
    exact Circle.exp_eq_exp.mpr ⟨a, rfl⟩
  · change Circle.exp (Φ x) = c x
    rw [e1 h, F2 x h]

end SphereFive
