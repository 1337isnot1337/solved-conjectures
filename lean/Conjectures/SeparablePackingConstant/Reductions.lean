import Conjectures.SeparablePackingConstant.Engine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.Round

/-!
# The two reductions of Section 1

Finite-dimensional spaces satisfy `γ(X) < 2` (Fact 5.15 of the source paper), and passing to the
completion does not decrease the constant.
-/

namespace SeparablePackingConstant

open Set Metric L1SumsPackingConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite-dimensional space has a 2-separated subgroup and a bounded set of representatives. -/
theorem exists_lattice [FiniteDimensional ℝ X] :
    ∃ (Λ : AddSubgroup X) (B : ℝ), (∀ w ∈ Λ, w ≠ 0 → 2 ≤ ‖w‖) ∧ ∀ x, ∃ w ∈ Λ, ‖x - w‖ ≤ B := by
  let b := Module.finBasis ℝ X
  let e := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have he : ∀ x i, |b.repr x i| ≤ ‖e‖ * ‖x‖ := fun x i =>
    (norm_le_pi_norm (e x) i).trans (e.le_opNorm x)
  set c := 2 * (‖e‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨{ carrier := {x | ∀ i, ∃ n : ℤ, b.repr x i = c * n}
            zero_mem' := fun i => ⟨0, by simp⟩
            add_mem' := fun {x y} hx hy i => by
              obtain ⟨n, hn⟩ := hx i
              obtain ⟨m, hm⟩ := hy i
              exact ⟨n + m, by rw [map_add, Finsupp.add_apply, hn, hm]; push_cast; ring⟩
            neg_mem' := fun {x} hx i => by
              obtain ⟨n, hn⟩ := hx i
              exact ⟨-n, by rw [map_neg, Finsupp.neg_apply, hn]; push_cast; ring⟩ },
    ∑ i, c * ‖b i‖, ?_, ?_⟩
  · intro w hw hw0
    obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
      by_contra! h
      exact hw0 (b.repr.injective (by ext i; simpa using h i))
    obtain ⟨n, hn⟩ := hw i
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hi hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have h2 := he w i
    rw [hn, abs_mul, abs_of_pos hc0] at h2
    have h3 : c ≤ ‖e‖ * ‖w‖ := by nlinarith
    by_contra! hlt
    nlinarith [norm_nonneg e]
  · intro x
    refine ⟨∑ i, (c * ⌊b.repr x i / c⌋ : ℝ) • b i, fun i => ⟨⌊b.repr x i / c⌋, ?_⟩, ?_⟩
    · rw [b.repr_sum_self]
    · nth_rw 1 [← b.sum_repr x]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← sub_smul, norm_smul]
      gcongr
      have h1 := Int.floor_le (b.repr x i / c)
      have h2 := Int.lt_floor_add_one (b.repr x i / c)
      rw [le_div_iff₀ hc0] at h1
      rw [div_lt_iff₀ hc0] at h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith

/-- **Fact 5.15 of the source paper.** Finite-dimensional spaces satisfy `γ(X) < 2`. -/
theorem gamma_lt_two_of_finiteDimensional [FiniteDimensional ℝ X] : gamma X < 2 := by
  obtain ⟨Λ, B, hΛ, hB⟩ := exists_lattice (X := X)
  have := FiniteDimensional.proper ℝ X
  -- a maximal 2-separated set that is invariant under the lattice
  obtain ⟨m, hm⟩ := zorn_subset {D : Set X | TwoSeparated D ∧ ∀ d ∈ D, ∀ w ∈ Λ, d + w ∈ D} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro d ⟨s, hs, hds⟩ d' ⟨s', hs', hds'⟩ hne
      rcases hchain.total hs hs' with h | h
      · exact (hc hs').1 d (h hds) d' hds' hne
      · exact (hc hs).1 d hds d' (h hds') hne
    · rintro d ⟨s, hs, hds⟩ w hw
      exact ⟨s, hs, (hc hs).2 d hds w hw⟩)
  have hnear : ∀ x, ∃ d ∈ m, ‖x - d‖ < 2 := by
    intro x
    by_contra! hx
    have hins : m ∪ {y | ∃ w ∈ Λ, y = x + w} ∈
        {D : Set X | TwoSeparated D ∧ ∀ d ∈ D, ∀ w ∈ Λ, d + w ∈ D} := by
      have hcross : ∀ d ∈ m, ∀ w ∈ Λ, 2 ≤ ‖x + w - d‖ := by
        intro d hd w hw
        have := hx _ (hm.prop.2 d hd (-w) (neg_mem hw))
        rwa [show x - (d + -w) = x + w - d by abel] at this
      refine ⟨?_, ?_⟩
      · rintro d (hd | ⟨w, hw, rfl⟩) d' (hd' | ⟨w', hw', rfl⟩) hne
        · exact hm.prop.1 d hd d' hd' hne
        · rw [norm_sub_rev]; exact hcross d hd w' hw'
        · exact hcross d' hd' w hw
        · rw [add_sub_add_left_eq_sub]
          exact hΛ _ (sub_mem hw hw') (sub_ne_zero.2 fun h => hne (by rw [h]))
      · rintro d (hd | ⟨w, hw, rfl⟩) w' hw'
        · exact Or.inl (hm.prop.2 d hd w' hw')
        · exact Or.inr ⟨w + w', add_mem hw hw', by abel⟩
    have hxm : x ∈ m := by
      rw [hm.eq_of_subset hins subset_union_left]
      exact Or.inr ⟨0, zero_mem _, by simp⟩
    have := hx x hxm
    simp at this
    linarith
  have hne : m.Nonempty := (hnear 0).imp fun _ h => h.1
  have hinf : ∀ x, infDist x m < 2 := fun x => by
    obtain ⟨d, hd, h⟩ := hnear x
    exact (infDist_le_dist_of_mem hd).trans_lt (by rwa [dist_eq_norm])
  have hB0 : 0 ≤ B := by obtain ⟨w, -, h⟩ := hB 0; exact (norm_nonneg _).trans h
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : X) B).exists_isMaxOn
    ⟨0, by simpa using hB0⟩ (continuous_infDist_pt m).continuousOn
  set M := infDist z m with hM
  have hM2 : M < 2 := hinf z
  have hM0 : 0 ≤ M := infDist_nonneg
  have hdense : RDense m ((M + 2) / 2) := by
    intro x
    obtain ⟨w, hw, hxw⟩ := hB x
    have h1 : infDist (x - w) m ≤ M := hz (by simpa using hxw)
    obtain ⟨d, hd, hdx⟩ := (infDist_lt_iff hne).1 (h1.trans_lt (show M < (M + 2) / 2 by linarith))
    refine ⟨d + w, hm.prop.2 d hd w hw, ?_⟩
    rw [dist_eq_norm] at hdx
    rw [show x - (d + w) = x - w - d by abel]; exact hdx.le
  calc gamma X ≤ ENNReal.ofReal ((M + 2) / 2) :=
        sInf_le ⟨_, by linarith, rfl, m, hm.prop.1, hdense⟩
    _ < ENNReal.ofReal 2 := by rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; linarith
    _ = 2 := by simp

/-- **Reduction to complete spaces.** `γ(X) ≤ γ(X̂)` for the completion `X̂`. -/
theorem gamma_le_completion : gamma X ≤ gamma (UniformSpace.Completion X) := by
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl, D, hD, hDR⟩
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  set c : ℝ := e / (R + 1) with hc
  have hc0 : 0 < c := by positivity
  choose g hg using fun d : UniformSpace.Completion X =>
    UniformSpace.Completion.denseRange_coe.exists_dist_lt ((1 + c) • d) hc0
  have hg' : ∀ d, ‖(1 + c) • d - (g d : UniformSpace.Completion X)‖ < c := fun d => by
    rw [← dist_eq_norm]; exact hg d
  have hcR : (1 + c) * R + c = R + e := by rw [hc]; field_simp; ring
  rw [show (e : ENNReal) = ENNReal.ofReal e by simp, ← ENNReal.ofReal_add hR.le he'.le]
  refine sInf_le ⟨R + e, by positivity, rfl, g '' D, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩ hne
    have hdd : d ≠ d' := fun h => hne (by rw [h])
    have h1 := hD d hd d' hd' hdd
    rw [← UniformSpace.Completion.norm_coe, UniformSpace.Completion.coe_sub]
    have e1 : (1 + c) • (d - d') = ((g d : UniformSpace.Completion X) - g d') +
        (((1 + c) • d - g d) - ((1 + c) • d' - g d')) := by rw [smul_sub]; abel
    have h2 : ‖(1 + c) • (d - d')‖ = (1 + c) * ‖d - d'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 := norm_add_le ((g d : UniformSpace.Completion X) - g d')
      (((1 + c) • d - g d) - ((1 + c) • d' - g d'))
    rw [← e1, h2] at h3
    have h4 := norm_sub_le ((1 + c) • d - (g d : UniformSpace.Completion X))
      ((1 + c) • d' - g d')
    have h5 := hg' d
    have h6 := hg' d'
    nlinarith
  · intro x
    obtain ⟨d, hd, hdx⟩ := hDR ((1 + c)⁻¹ • (x : UniformSpace.Completion X))
    refine ⟨g d, mem_image_of_mem g hd, ?_⟩
    rw [← UniformSpace.Completion.norm_coe, UniformSpace.Completion.coe_sub, ← hcR]
    have e1 : (x : UniformSpace.Completion X) - g d =
        (1 + c) • ((1 + c)⁻¹ • (x : UniformSpace.Completion X) - d) + ((1 + c) • d - g d) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hg' d).le)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr

end SeparablePackingConstant
