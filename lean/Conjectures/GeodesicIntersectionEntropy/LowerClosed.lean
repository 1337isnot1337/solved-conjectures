import Conjectures.GeodesicIntersectionEntropy.Counts
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The lower rate for individual geodesics on a closed surface

Two published theorems enter as explicit hypotheses: the prime geodesic theorem of Huber and the
law of large numbers of Lalley for self-intersections. They give the lower bound of `LOWER.md`,
Section 1, for individual geodesics. At budgets `ε ≥ 1 / (2π²q)` this already determines the rate.
-/

open Set Filter Topology
open scoped MatrixGroups Pointwise UpperHalfPlane

namespace GeodesicIntersectionEntropy

variable {Γ : Subgroup SL(2, ℝ)}

/-- Oriented primitive closed geodesics of length at most `L`. -/
def geodesics (Γ : Subgroup SL(2, ℝ)) (L : ℝ) : Set (ConjClasses Γ) :=
  {c | ∃ g : Γ, IsGeod Γ g ∧ ConjClasses.mk g = c ∧ trLength g ≤ L}

/-- The conclusion of Huber's prime geodesic theorem for a closed surface: the number of oriented
primitive closed geodesics of length at most `L` is asymptotic to `e ^ L / L`. -/
def HuberLaw (Γ : Subgroup SL(2, ℝ)) : Prop :=
  Tendsto (fun L => ((geodesics Γ L).ncard : ℝ) / (Real.exp L / L)) atTop (𝓝 1)

/-- The self-pairing `i = 2J` of a class is within `δ ℓ²` of `ℓ² / (π²q)`. -/
def NearTypical (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) (c : ConjClasses Γ) : Prop :=
  ∃ n : ℕ, crossings Γ {c} = n ∧
    |2 * n / classLength Γ c ^ 2 - 1 / (Real.pi ^ 2 * negEuler Γ)| < δ

/-- The conclusion of Lalley's law of large numbers, in the form quoted by Aougab and Souto before
their Lemma 2.2: for every `δ > 0` the proportion of geodesics of length at most `L` whose
normalized self-pairing differs from `1 / (π²q)` by `δ` or more tends to zero. -/
def LalleyLaw (Γ : Subgroup SL(2, ℝ)) : Prop :=
  ∀ δ > 0, Tendsto (fun L => (({c ∈ geodesics Γ L | ¬ NearTypical Γ δ c}).ncard : ℝ) /
    (geodesics Γ L).ncard) atTop (𝓝 0)

theorem geodesics_finite (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) (L : ℝ) :
    (geodesics Γ L).Finite := by
  obtain ⟨_, _, h⟩ := short_classes_bound hΓ hC
  exact (h L).1.subset fun c ⟨g, hg, hc, hl⟩ => ⟨g, hg.hyp, hc, hl⟩

/-- Typical geodesics of length at most `H` satisfy the crossing bound. -/
theorem typical_count_le (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) {δ H L K : ℝ}
    (hHL : H ≤ L) (hK : (1 / (Real.pi ^ 2 * negEuler Γ) + δ) / 2 * H ^ 2 ≤ K)
    (hpos : 0 ≤ 1 / (Real.pi ^ 2 * negEuler Γ) + δ) :
    {c ∈ geodesics Γ H | NearTypical Γ δ c}.ncard ≤ countG Γ L K * 2 := by
  classical
  have hf := unoriented_finite hΓ hC L K
  have hsub : {c ∈ geodesics Γ H | NearTypical Γ δ c} ⊆
      ⋃₀ (unoriented Γ '' {g | Admissible Γ L K g}) := by
    rintro _ ⟨⟨g, hg, rfl, hl⟩, n, hn, hδ⟩
    refine ⟨unoriented Γ g, ⟨g, ⟨hg, ?_, n, hn, ?_⟩, rfl⟩, Or.inl rfl⟩
    · rw [classLength_mk]; exact hl.trans hHL
    · rw [classLength_mk] at hδ
      have hlen := trLength_pos hg.hyp
      have h1 := (abs_lt.1 hδ).2
      have h2 : 2 * (n : ℝ) / trLength g ^ 2 < 1 / (Real.pi ^ 2 * negEuler Γ) + δ := by linarith
      rw [div_lt_iff₀ (by positivity)] at h2
      have h3 : trLength g ^ 2 ≤ H ^ 2 := by gcongr
      have h4 := mul_le_mul_of_nonneg_left h3 hpos
      linarith
  have hfin : ∀ U ∈ hf.toFinset, (U : Set (ConjClasses Γ)).ncard ≤ 2 := by
    intro U hU
    obtain ⟨g, -, rfl⟩ := (Set.Finite.mem_toFinset hf).1 hU
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
  have hUfin : ∀ U ∈ unoriented Γ '' {g | Admissible Γ L K g}, U.Finite := by
    rintro _ ⟨g, -, rfl⟩; exact (finite_singleton _).insert _
  refine (ncard_le_ncard hsub (hf.sUnion hUfin)).trans ?_
  have h1 : ⋃₀ (unoriented Γ '' {g | Admissible Γ L K g}) = ⋃ U ∈ hf.toFinset, U := by
    ext c; simp
  rw [h1, countG, ncard_eq_toFinset_card _ hf]
  refine (Finset.set_ncard_biUnion_le _ _).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ hfin

/-- Lower bound at one scale `s` for the length. -/
theorem le_rateInf_of_scale (hΓ : IsSurfaceGroup Γ) (hcl : IsClosedSurface Γ) (hH : HuberLaw Γ)
    (hL : LalleyLaw Γ) (hq : 0 < negEuler Γ) {δ s ε : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hε : (1 / (Real.pi ^ 2 * negEuler Γ) + δ) / 2 * s ^ 2 ≤ ε) :
    s ≤ rateInf (countG Γ) ε := by
  have hC := hcl.meetsCompactPart
  have hscale : Tendsto (fun L : ℝ => s * L) atTop atTop := tendsto_id.const_mul_atTop hs
  have e1 := hscale.eventually (hH.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num))
  have e2 := hscale.eventually ((hL δ hδ).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))
  have hlow : ∀ᶠ L in atTop, s - Real.log (8 * (s * L)) / L ≤ logRate (countG Γ) ε L := by
    filter_upwards [e1, e2, eventually_gt_atTop 0] with L h1 h2 hL0
    have hH0 : 0 < s * L := by positivity
    have hK : (1 / (Real.pi ^ 2 * negEuler Γ) + δ) / 2 * (s * L) ^ 2 ≤ ε * L ^ 2 := by
      rw [mul_pow, ← mul_assoc]; gcongr
    have hcount := typical_count_le (Γ := Γ) hΓ hC (L := L) (mul_le_of_le_one_left hL0.le hs1) hK
      (by positivity)
    have hfin := geodesics_finite hΓ hC (s * L)
    have hsplit : (geodesics Γ (s * L)).ncard ≤
        {c ∈ geodesics Γ (s * L) | NearTypical Γ δ c}.ncard +
          {c ∈ geodesics Γ (s * L) | ¬ NearTypical Γ δ c}.ncard := by
      refine le_trans (ncard_le_ncard ?_
        ((hfin.subset (sep_subset _ _)).union (hfin.subset (sep_subset _ _)))) (ncard_union_le _ _)
      intro c hc
      by_cases h : NearTypical Γ δ c
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, h⟩
    rw [lt_div_iff₀ (by positivity)] at h1
    have hpos : 0 < ((geodesics Γ (s * L)).ncard : ℝ) := lt_trans (by positivity) h1
    rw [div_lt_iff₀ hpos] at h2
    have hsplit' : ((geodesics Γ (s * L)).ncard : ℝ) ≤
        {c ∈ geodesics Γ (s * L) | NearTypical Γ δ c}.ncard +
          {c ∈ geodesics Γ (s * L) | ¬ NearTypical Γ δ c}.ncard := by exact_mod_cast hsplit
    have hcount' : ({c ∈ geodesics Γ (s * L) | NearTypical Γ δ c}.ncard : ℝ) ≤
        countG Γ L (ε * L ^ 2) * 2 := by exact_mod_cast hcount
    have hmain : Real.exp (s * L) / (8 * (s * L)) ≤ countG Γ L (ε * L ^ 2) := by
      have : Real.exp (s * L) / (8 * (s * L)) = 1 / 8 * (Real.exp (s * L) / (s * L)) := by
        field_simp
      rw [this]; linarith
    have hlog := Real.log_le_log (by positivity) hmain
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
    rw [logRate, le_div_iff₀ hL0, sub_mul, div_mul_cancel₀ _ hL0.ne']
    exact hlog
  have hlim : Tendsto (fun L : ℝ => s - Real.log (8 * (s * L)) / L) atTop (𝓝 s) := by
    have h1 : Tendsto (fun L : ℝ => 8 * s * L) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto h1).tendsto_div_nhds_zero
    have h3 := (h2.const_mul (8 * s)).const_sub s
    rw [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL0
    simp only [Function.comp, id]
    rw [← mul_assoc]; field_simp
  have hb := (countN_expBounded hΓ hC).mono (countG_le_countN hΓ hC)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf hlow hlim.isBoundedUnder_ge (hb ε).isCoboundedUnder_ge

/-- The lower rate for individual geodesics on a closed surface, from the theorems of Huber and
Lalley. -/
theorem sharpRate_le_rateInf_countG (hΓ : IsSurfaceGroup Γ) (hcl : IsClosedSurface Γ)
    (hH : HuberLaw Γ) (hL : LalleyLaw Γ) (hq : 0 < negEuler Γ) {ε : ℝ} (hε : 0 < ε) :
    sharpRate (negEuler Γ) ε ≤ rateInf (countG Γ) ε := by
  set q := negEuler Γ
  have hpi := Real.pi_pos
  set f : ℝ → ℝ := fun δ => min 1 √(ε / ((1 / (Real.pi ^ 2 * q) + δ) / 2))
  have hκ : 0 < 1 / (Real.pi ^ 2 * q) := by positivity
  have hf0 : f 0 = sharpRate q ε := by
    simp only [f, sharpRate, add_zero]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), mul_mul_mul_comm,
      Real.mul_self_sqrt (by positivity)]
    field_simp
  have hcont : ContinuousAt f 0 := by
    refine ContinuousAt.inf continuousAt_const (Real.continuous_sqrt.continuousAt.comp ?_)
    refine continuousAt_const.div (by fun_prop) ?_
    rw [add_zero]; positivity
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (sharpRate q ε)) := by
    rw [← hf0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  have hA : 0 < (1 / (Real.pi ^ 2 * q) + δ) / 2 := by positivity
  refine le_rateInf_of_scale hΓ hcl hH hL hq hδ (lt_min one_pos (Real.sqrt_pos.2 (by positivity)))
    (min_le_left _ _) ?_
  have h1 : f δ ^ 2 ≤ ε / ((1 / (Real.pi ^ 2 * q) + δ) / 2) := by
    rw [← Real.sq_sqrt (show 0 ≤ ε / ((1 / (Real.pi ^ 2 * q) + δ) / 2) by positivity)]
    have : 0 ≤ f δ := le_min zero_le_one (Real.sqrt_nonneg _)
    gcongr
    exact min_le_right _ _
  calc _ ≤ (1 / (Real.pi ^ 2 * q) + δ) / 2 * (ε / ((1 / (Real.pi ^ 2 * q) + δ) / 2)) := by gcongr
    _ = ε := by field_simp

theorem sharpRate_eq_one {q ε : ℝ} (hq : 0 < q) (hε : 1 / (2 * Real.pi ^ 2 * q) ≤ ε) :
    sharpRate q ε = 1 := by
  refine min_eq_left ?_
  have hpi := Real.pi_pos
  have h0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  rw [div_le_iff₀ (by positivity)] at hε
  rw [← abs_of_pos hpi, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
  exact Real.one_le_sqrt.2 (by nlinarith)

/-- On a closed surface and at every budget `ε ≥ 1 / (2π²q)`, the count `N` of multicurves and the
count `G` of geodesics have the exact rate `min {1, π √(2qε)} = 1`, given the theorems of Huber
and Lalley. -/
theorem closed_surface_limit_large_budget (hΓ : IsSurfaceGroup Γ) (hcl : IsClosedSurface Γ)
    (hH : HuberLaw Γ) (hL : LalleyLaw Γ) (hq : 0 < negEuler Γ) {ε : ℝ}
    (hε : 1 / (2 * Real.pi ^ 2 * negEuler Γ) ≤ ε) :
    Tendsto (logRate (countN Γ) ε) atTop (𝓝 (sharpRate (negEuler Γ) ε)) ∧
      Tendsto (logRate (countG Γ) ε) atTop (𝓝 (sharpRate (negEuler Γ) ε)) := by
  have hC := hcl.meetsCompactPart
  have h0 : 0 < ε := lt_of_lt_of_le (by have := Real.pi_pos; positivity) hε
  have hlow := sharpRate_le_rateInf_countG hΓ hcl hH hL hq h0
  have hup : rateSup (countN Γ) ε ≤ sharpRate (negEuler Γ) ε := by
    rw [sharpRate_eq_one hq hε]; exact rateSup_countN_le_one hΓ hC ε
  exact ⟨fixed_budget_limit (countN_expBounded hΓ hC) (countG_le_countN hΓ hC)
      (fun _ _ => le_rfl) hup hlow,
    fixed_budget_limit (countN_expBounded hΓ hC) (fun _ _ => le_rfl) (countG_le_countN hΓ hC)
      hup hlow⟩

end GeodesicIntersectionEntropy
