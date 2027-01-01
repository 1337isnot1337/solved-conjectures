import Conjectures.GeodesicIntersectionEntropy.LowerClosed
import Conjectures.GeodesicIntersectionEntropy.Encoding
import Conjectures.GeodesicIntersectionEntropy.Projection
import Conjectures.GeodesicIntersectionEntropy.Excursions
import Conjectures.GeodesicIntersectionEntropy.Covers
import Conjectures.GeodesicIntersectionEntropy.Names

/-!
# Entropy of curves with a quadratic intersection bound

This is a partial formalization of `results/geodesic-intersection-entropy`.

For a hyperbolic surface `Γ \ ℍ`, `countN`, `countG` and `countP` count multicurves, unoriented
geodesics and topological types with length at most `L` and at most `K` crossings. The written
theorem says that all three have the small-budget limit `π √(2q)`, and on closed surfaces the rate
`min {1, π √(2qε)}` at every budget.

Proved here for actual surfaces:

* `rates_le_one`: the rates are at most one, on closed surfaces and on surfaces with a truncated
  Nielsen core.
* `rate_div_sqrt_monotone`: `h(ε) / √ε` is nonincreasing for all three counts.
* `closed_surface_limit_large_budget`: the exact rate for `N` and `G` on a closed surface when
  `ε ≥ 1 / (2π²q)`, assuming the published theorems of Huber and Lalley.

The upper bound `π √(2qε)` is not proved. The theorems below whose names end in `_of_upper` and
`_of_bounds` take the missing bounds as hypotheses. They are deductions, not proofs of the theorem.
-/

open Filter Topology
open scoped MatrixGroups

namespace GeodesicIntersectionEntropy

variable {Γ : Subgroup SL(2, ℝ)}

/-- The unrestricted upper bound of `WINDING.md`: all upper rates are at most one. -/
theorem rates_le_one (hΓ : IsSurfaceGroup Γ) (hC : IsClosedSurface Γ ∨ HasTruncatedCore Γ)
    (ε : ℝ) : rateSup (countP Γ) ε ≤ 1 ∧ rateSup (countG Γ) ε ≤ 1 ∧ rateSup (countN Γ) ε ≤ 1 := by
  have hM : MeetsCompactPart Γ := hC.elim (·.meetsCompactPart) (·.meetsCompactPart)
  have hN := rateSup_countN_le_one hΓ hM ε
  have hG := (rateSup_mono (countG_le_countN hΓ hM) (countN_expBounded hΓ hM) ε).trans hN
  have hP := (rateSup_mono (countP_le_countG hΓ hM)
    ((countN_expBounded hΓ hM).mono (countG_le_countN hΓ hM)) ε).trans hG
  exact ⟨hP, hG, hN⟩

/-- The note on existence in `ENTROPY.md` for each of the three counts `A`: both `h⁺(ε) / √ε` and
`h⁻(ε) / √ε` are nonincreasing for `ε > 0`. -/
theorem rate_div_sqrt_monotone (hΓ : IsSurfaceGroup Γ)
    (hC : IsClosedSurface Γ ∨ HasTruncatedCore Γ) {A : ℝ → ℝ → ℕ}
    (hA : A = countN Γ ∨ A = countG Γ ∨ A = countP Γ) :
    AntitoneOn (fun ε => rateSup A ε / √ε) (Set.Ioi 0) ∧
      AntitoneOn (fun ε => rateInf A ε / √ε) (Set.Ioi 0) := by
  have hM : MeetsCompactPart Γ := hC.elim (·.meetsCompactPart) (·.meetsCompactPart)
  have hN := countN_expBounded hΓ hM
  have hG := hN.mono (countG_le_countN hΓ hM)
  rcases hA with rfl | rfl | rfl
  · exact rate_div_sqrt_antitone (countN_mono hΓ hM) hN
  · exact rate_div_sqrt_antitone (countG_mono hΓ hM) hG
  · exact rate_div_sqrt_antitone (countP_mono hΓ hM) (hG.mono (countP_le_countG hΓ hM))

/-- Deduction of formula (2) of `ENTROPY.md` for `N` and `G`. The hypothesis `upper` is the bound
of `PIECES.md` at the budget `ε`, which is not proved here. -/
theorem closed_surface_limit_of_upper (hΓ : IsSurfaceGroup Γ) (hcl : IsClosedSurface Γ)
    (hH : HuberLaw Γ) (hL : LalleyLaw Γ) (hq : 0 < negEuler Γ) {ε : ℝ} (hε : 0 < ε)
    (upper : rateSup (countN Γ) ε ≤ Real.pi * √(2 * negEuler Γ * ε)) :
    Tendsto (logRate (countN Γ) ε) atTop (𝓝 (min 1 (Real.pi * √(2 * negEuler Γ * ε)))) ∧
      Tendsto (logRate (countG Γ) ε) atTop (𝓝 (min 1 (Real.pi * √(2 * negEuler Γ * ε)))) := by
  have hM := hcl.meetsCompactPart
  have hlow := sharpRate_le_rateInf_countG hΓ hcl hH hL hq hε
  have hup := le_min (rateSup_countN_le_one hΓ hM ε) upper
  exact ⟨fixed_budget_limit (countN_expBounded hΓ hM) (countG_le_countN hΓ hM)
      (fun _ _ => le_rfl) hup hlow,
    fixed_budget_limit (countN_expBounded hΓ hM) (fun _ _ => le_rfl) (countG_le_countN hΓ hM)
      hup hlow⟩

/-- Deduction of formula (1) of `ENTROPY.md` for all three counts. The hypotheses `upper`, from
`PIECES.md` and `WINDING.md`, and `lower`, which is (2) of `LOWER.md`, are not proved here. -/
theorem small_budget_limit_of_bounds (hΓ : IsSurfaceGroup Γ)
    (hC : IsClosedSurface Γ ∨ HasTruncatedCore Γ) (hq : 0 < negEuler Γ)
    (upper : ∀ ε > 0, rateSup (countN Γ) ε ≤ Real.pi * √(2 * negEuler Γ * ε))
    (lower : ∀ c < Real.pi * √(2 * negEuler Γ),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ rateInf (countP Γ) ε / √ε)
    {A : ℝ → ℝ → ℕ} (hA : A = countN Γ ∨ A = countG Γ ∨ A = countP Γ) :
    Tendsto (fun ε => rateInf A ε / √ε) (𝓝[>] 0) (𝓝 (Real.pi * √(2 * negEuler Γ))) ∧
      Tendsto (fun ε => rateSup A ε / √ε) (𝓝[>] 0) (𝓝 (Real.pi * √(2 * negEuler Γ))) := by
  have hM : MeetsCompactPart Γ := hC.elim (·.meetsCompactPart) (·.meetsCompactPart)
  have hN := countN_expBounded hΓ hM
  have hup : ∀ ε > 0, rateSup (countN Γ) ε ≤ sharpRate (negEuler Γ) ε := fun ε hε =>
    le_min (rateSup_countN_le_one hΓ hM ε) (upper ε hε)
  have hPG := countP_le_countG hΓ hM
  have hGN := countG_le_countN hΓ hM
  rcases hA with rfl | rfl | rfl
  · exact small_budget_limit hq hN (fun L K => (hPG L K).trans (hGN L K)) (fun _ _ => le_rfl)
      hup lower
  · exact small_budget_limit hq hN hPG hGN hup lower
  · exact small_budget_limit hq hN (fun _ _ => le_rfl) (fun L K => (hPG L K).trans (hGN L K))
      hup lower

end GeodesicIntersectionEntropy

namespace GeodesicIntersectionEntropy

open Filter Topology Set
open scoped MatrixGroups Pointwise UpperHalfPlane

/-! ## Additions -/

section Additions

variable {Γ : Subgroup SL(2, ℝ)}

theorem SameType.refl (g : Γ) : SameType Γ g g :=
  ⟨Homeomorph.refl ℍ, MulEquiv.refl Γ, fun _ _ => rfl, Or.inl rfl⟩

theorem SameType.symm {g h : Γ} (hs : SameType Γ g h) : SameType Γ h g := by
  obtain ⟨f, φ, hf, hm⟩ := hs
  have hback : SameType Γ (φ g) g := by
    refine ⟨f.symm, φ.symm, fun k z => ?_, Or.inl (by simp)⟩
    apply f.injective
    rw [hf]; simp
  rcases hm with hm | hm
  · exact hback.of_mk hm
  · have h1 := (hback.of_mk (Set.mem_singleton_iff.1 hm)).inv
    rwa [inv_inv] at h1

theorem SameType.trans {g h k : Γ} (h₁ : SameType Γ g h) (h₂ : SameType Γ h k) :
    SameType Γ g k := by
  obtain ⟨f, φ, hf, hm⟩ := h₁
  have h3 : SameType Γ (φ g) k := by
    rcases hm with hm | hm
    · exact h₂.of_mk hm.symm
    · exact h₂.inv.of_mk (Set.mem_singleton_iff.1 hm).symm
  obtain ⟨f', ψ, hf', hm'⟩ := h3
  exact ⟨f.trans f', φ.trans ψ, fun c z => by simp [hf, hf'], hm'⟩

/-- Two geodesics give the same element in the definition of `countP` exactly when they have the
same topological type. -/
theorem sameType_set_eq_iff (g h : Γ) :
    {k : Γ | SameType Γ g k} = {k : Γ | SameType Γ h k} ↔ SameType Γ g h := by
  constructor
  · intro e
    have : h ∈ {k : Γ | SameType Γ g k} := e ▸ SameType.refl h
    exact this
  · intro hs
    ext k
    exact ⟨fun hk => hs.symm.trans hk, fun hk => hs.trans hk⟩

/-- Section 3 of `WINDING.md`: the number of components of a multicurve of length at most `L` is
`o(L)`, uniformly in the multicurve and in the crossing budget. -/
theorem components_le (hΓ : IsSurfaceGroup Γ) (hC : MeetsCompactPart Γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in atTop, ∀ K : ℝ, ∀ M ∈ multicurves Γ L K, (M.card : ℝ) ≤ η * L := by
  classical
  obtain ⟨_, _, hfin⟩ := short_classes_bound hΓ hC
  set B := 2 / η
  have hB : 0 < B := by positivity
  set S := (hfin B).1.toFinset
  filter_upwards [eventually_ge_atTop (2 * (S.card : ℝ) / η)] with L hL K M hM
  obtain ⟨hM, hlen, -⟩ := hM
  have hlong : ∀ c ∈ M \ S, B ≤ classLength Γ c := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hc
    by_contra hlt
    exact h2 ((Set.Finite.mem_toFinset _).2
      (mem_shortClasses (fun g hg => hM.geod g (hg ▸ h1)) (not_le.1 hlt).le))
  have h1 : ((M \ S).card : ℝ) * B ≤ L := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ hlong).trans (le_trans ?_ hlen)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun c _ _ => classLength_nonneg c
  have h2 : (M.card : ℝ) ≤ (M \ S).card + S.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h3 : ((M \ S).card : ℝ) ≤ η * L / 2 := by
    have e : (M \ S).card * B = ((M \ S).card : ℝ) * 2 / η := by simp only [B]; ring
    rw [e, div_le_iff₀ hη] at h1
    linarith
  rw [div_le_iff₀ hη] at hL
  linarith

/-- The end of the counting lemma for a surface with boundary, where only the trivial cover is
used: the bound (1) of `PIECES.md` with `d = 1` and `Q = q` already gives the rate. -/
theorem rateSup_le_of_trivial_cover {N : ℝ → ℝ → ℕ} {ε q : ℝ} (C : ℝ) (err : ℝ → ℝ)
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ L in atTop, Real.log (N L (ε * L ^ 2)) ≤
      2 * Real.pi * √(q * (ε * L ^ 2 / 2 + C * L ^ (7 / 4 : ℝ))) + err L * L) :
    rateSup N ε ≤ Real.pi * √(2 * q * ε) := by
  refine rateSup_le_of_covers (fun d => d * q) (fun d => C / d) (fun _ => err) ?_
    (fun _ _ => herr) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
  · intro d hd
    filter_upwards [h] with L hL
    have : (d : ℝ) ≠ 0 := by positivity
    have e : (d : ℝ) * q * (ε * L ^ 2 / (2 * d) + C / d * L ^ (7 / 4 : ℝ)) =
        q * (ε * L ^ 2 / 2 + C * L ^ (7 / 4 : ℝ)) := by field_simp
    rw [e]; exact hL

end Additions

end GeodesicIntersectionEntropy
