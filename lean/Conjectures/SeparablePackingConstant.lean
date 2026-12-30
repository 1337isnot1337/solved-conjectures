import Conjectures.SeparablePackingConstant.UniformlyConvex
import Conjectures.SeparablePackingConstant.SuperReflexive
import Conjectures.SeparablePackingConstant.Reductions
import Conjectures.SeparablePackingConstant.ContinuousFunctions
import Conjectures.SeparablePackingConstant.C0Lattice
import Conjectures.SeparablePackingConstant.Cubes

/-!
# Separable and super-reflexive spaces have packing and covering constant below 2

`gamma X` is the infimum of all `r > 0` for which the real normed space `X` has a 2-separated
`r`-dense subset, and `gammaStar X` is the same infimum over subgroups. Both definitions come from
`Conjectures.L1SumsPackingConstant.Basic` and take values in `ℝ≥0∞`.

* `theorem_1`, `theorem_1_c0`: separable normed spaces satisfy `γ(X) < 2`, and `γ(X) ≤ 16/9` if the
  completion contains an isomorphic copy of `c₀`.
* `theorem_2`, `theorem_2_modulus`: super-reflexive Banach spaces satisfy `γ(X) < 2`, and
  `γ(X) ≤ 2 - Δ(1/3)/20` in infinite dimension for every equivalent uniformly convex norm.
* `theorem_3_separable`, `theorem_3_c0`, `theorem_3_superReflexive`, `theorem_3_modulus`: the same
  bounds for `γ*(X)` when `X` is an infinite-dimensional Banach space.
* `proposition_6_1`: `γ*(C(K)) = 1` for every nonempty compact metrisable space `K`.

No published theorem is assumed. James' distortion theorem for `c₀`, the case of the
Bessaga–Pełczyński theorem that is needed and the Nash-Williams theorem for fronts are proved in the
submodules. Enflo's renorming theorem is not used: for super-reflexive spaces the bound follows from
a bound on the depth of separated dyadic trees.
-/

namespace SeparablePackingConstant

open Set L1SumsPackingConstant
open scoped ENNReal

universe u

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem ofReal_lt_two {r : ℝ} (hr : r < 2) : ENNReal.ofReal r < 2 := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact hr

omit [NormedSpace ℝ X] in
/-- A maximal 2-separated set is 2-dense, so `γ(X) ≤ 2`. -/
theorem gamma_le_two : gamma X ≤ 2 := by
  obtain ⟨D, hD⟩ := zorn_subset {D : Set X | TwoSeparated D} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ hxy
    rcases hchain.total hs ht with h | h
    exacts [hc ht x (h hx) y hy hxy, hc hs x hx y (h hy) hxy])
  refine sInf_le ⟨2, by norm_num, by simp, D, hD.prop, fun x => ?_⟩
  by_contra! h
  have hins : TwoSeparated (insert x D) := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · exact (h b hb).le
    · rw [norm_sub_rev]; exact (h a ha).le
    · exact hD.prop a ha b hb hab
  have hx := hD.le_of_ge hins (subset_insert x D) (mem_insert x D)
  have := h x hx
  rw [sub_self, norm_zero] at this
  linarith

/-- The trivial bounds `1 ≤ γ(X) ≤ 2` for `X ≠ {0}`. -/
theorem gamma_mem_Icc [Nontrivial X] : gamma X ∈ Icc 1 2 := ⟨one_le_gamma, gamma_le_two⟩

/-- **Theorem 3 (1).** A separable infinite-dimensional Banach space satisfies `γ*(X) < 2`. -/
theorem theorem_3_separable [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hdim : ¬ FiniteDimensional ℝ X) : gammaStar X < 2 := by
  by_cases hS : PropertyS X
  · obtain ⟨δ, hδ, hδ2, v, hv⟩ := hS
    exact (gammaStar_le_of_isSpread hδ hδ2 hv).trans_lt (ofReal_lt_two (by linarith))
  · exact (proposition_4_2 hdim hS).gammaStar_le.trans_lt (ofReal_lt_two (by norm_num))

/-- **Theorem 3 (1), the bound for spaces that contain `c₀`.** Completeness and infinite dimension
are not needed as hypotheses. -/
theorem theorem_3_c0 [TopologicalSpace.SeparableSpace X] (h : ContainsC0 X) :
    gammaStar X ≤ ENNReal.ofReal (16 / 9) := h.gammaStar_le

/-- **Theorem 1.** Every separable real normed space satisfies `γ(X) < 2`. -/
theorem theorem_1 [TopologicalSpace.SeparableSpace X] : gamma X < 2 := by
  by_cases hdim : FiniteDimensional ℝ X
  · exact gamma_lt_two_of_finiteDimensional
  · have h : ¬ FiniteDimensional ℝ (UniformSpace.Completion X) := fun _ => hdim
      (FiniteDimensional.of_injective
        (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := X)).toLinearMap
        (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := X)).injective)
    exact (gamma_le_completion.trans gamma_le_gammaStar).trans_lt (theorem_3_separable h)

/-- **Theorem 1, second part.** If the completion of the separable space `X` contains an isomorphic
copy of `c₀`, then `γ(X) ≤ 16/9`. -/
theorem theorem_1_c0 [TopologicalSpace.SeparableSpace X]
    (h : ContainsC0 (UniformSpace.Completion X)) : gamma X ≤ ENNReal.ofReal (16 / 9) :=
  (gamma_le_completion.trans gamma_le_gammaStar).trans (theorem_3_c0 h)

/-- **Proposition 5.1.** -/
theorem proposition_5_1 [TopologicalSpace.SeparableSpace X] (h : ContainsC0 X) :
    gamma X ≤ ENNReal.ofReal (16 / 9) := gamma_le_gammaStar.trans (theorem_3_c0 h)

/-- **Theorem 3 (2), the strict bound.** An infinite-dimensional super-reflexive Banach space, of
any density, satisfies `γ*(X) < 2`. -/
theorem theorem_3_superReflexive {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hX : IsSuperReflexive X) (hdim : ¬ FiniteDimensional ℝ X) :
    gammaStar X < 2 := hX.gammaStar_lt_two hdim

/-- **Theorem 3 (2), the explicit bound**, for every equivalent uniformly convex norm `N`. -/
theorem theorem_3_modulus (hdim : ¬ FiniteDimensional ℝ X) {N : Seminorm ℝ X}
    (hN : IsEquivalentNorm N) (hc : IsUniformlyConvexNorm N) :
    gammaStar X ≤ ENNReal.ofReal (2 - modulus N (1 / 3) / 20) :=
  gammaStar_le_of_modulus hdim hN (hc _ (by norm_num) (by norm_num))

/-- **Theorem 2.** Every super-reflexive Banach space, of any density and any dimension, satisfies
`γ(X) < 2`. -/
theorem theorem_2 {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsSuperReflexive X) : gamma X < 2 := by
  by_cases hdim : FiniteDimensional ℝ X
  · exact gamma_lt_two_of_finiteDimensional
  · exact gamma_le_gammaStar.trans_lt (theorem_3_superReflexive hX hdim)

/-- **Theorem 2, the explicit bound**, for every equivalent uniformly convex norm `N`. -/
theorem theorem_2_modulus (hdim : ¬ FiniteDimensional ℝ X) {N : Seminorm ℝ X}
    (hN : IsEquivalentNorm N) (hc : IsUniformlyConvexNorm N) :
    gamma X ≤ ENNReal.ofReal (2 - modulus N (1 / 3) / 20) :=
  gamma_le_gammaStar.trans (theorem_3_modulus hdim hN hc)

/-- **Proposition 6.1.** `γ*(C(K)) = 1` for every nonempty compact metrisable space `K`. -/
theorem proposition_6_1 {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] [Nonempty K] : gammaStar C(K, ℝ) = 1 :=
  gammaStar_continuousMap

open Filter Topology

section lpBound

variable {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]

/-- If `z n` tends to `0` in every coordinate and `‖z n‖` tends to `ζ`, then `‖w + z n‖ ^ p` tends
to `‖w‖ ^ p + ζ ^ p`. -/
theorem lp_tendsto_norm_add (hp : p ≠ ∞) (U : Ultrafilter ℕ) {z : ℕ → lp (fun _ : ℕ => ℝ) p}
    {ζ : ℝ} (hz : ∀ i, Tendsto (fun n => z n i) U (𝓝 0)) (hζ : Tendsto (fun n => ‖z n‖) U (𝓝 ζ))
    (w : lp (fun _ : ℕ => ℝ) p) :
    Tendsto (fun n => ‖w + z n‖ ^ p.toReal) U (𝓝 (‖w‖ ^ p.toReal + ζ ^ p.toReal)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  have hζ0 : 0 ≤ ζ := ge_of_tendsto' hζ fun n => norm_nonneg _
  -- finitely supported vectors
  have hfin : ∀ (s : Finset ℕ) (v : lp (fun _ : ℕ => ℝ) p), (∀ i ∉ s, v i = 0) →
      Tendsto (fun n => ‖v + z n‖ ^ p.toReal) U (𝓝 (‖v‖ ^ p.toReal + ζ ^ p.toReal)) := by
    intro s v hv
    have key : ∀ n, ‖v + z n‖ ^ p.toReal =
        ∑ i ∈ s, (‖v i + z n i‖ ^ p.toReal - ‖z n i‖ ^ p.toReal) + ‖z n‖ ^ p.toReal := by
      intro n
      have h := (lp.hasSum_norm hq (v + z n)).sub (lp.hasSum_norm hq (z n))
      have h' : HasSum (fun i => ‖(v + z n) i‖ ^ p.toReal - ‖z n i‖ ^ p.toReal)
          (∑ i ∈ s, (‖(v + z n) i‖ ^ p.toReal - ‖z n i‖ ^ p.toReal)) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => by
          rw [lp.coeFn_add, Pi.add_apply, hv i hi, zero_add, sub_self])
      have := h.unique h'
      simp only [lp.coeFn_add, Pi.add_apply] at this
      linarith
    have hv' : ‖v‖ ^ p.toReal = ∑ i ∈ s, (‖v i + 0‖ ^ p.toReal - ‖(0 : ℝ)‖ ^ p.toReal) := by
      have h' : HasSum (fun i => ‖v i‖ ^ p.toReal) (∑ i ∈ s, ‖v i‖ ^ p.toReal) :=
        hasSum_sum_of_ne_finset_zero
          (fun i hi => by rw [hv i hi, norm_zero, Real.zero_rpow hq.ne'])
      rw [(lp.hasSum_norm hq v).unique h']
      simp only [add_zero, norm_zero, Real.zero_rpow hq.ne', sub_zero]
    simp only [key]
    rw [hv']
    refine Tendsto.add (tendsto_finsetSum _ fun i _ => Tendsto.sub ?_ ?_)
      (hζ.rpow_const (Or.inr hq.le))
    · exact ((tendsto_const_nhds.add (hz i)).norm).rpow_const (Or.inr hq.le)
    · exact (hz i).norm.rpow_const (Or.inr hq.le)
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ n in (U : Filter ℕ), ‖z n‖ ≤ B :=
    ⟨ζ + 1, hζ.eventually_le_const (by linarith)⟩
  obtain ⟨l, -, hl⟩ := exists_ultralimit (F := U) (a := fun n => min ‖w + z n‖ (‖w‖ + |B|))
    (b := ‖w‖ + |B|) (fun n => by
      rw [abs_of_nonneg (le_min (norm_nonneg _) (by positivity))]; exact min_le_right _ _)
  have hl : Tendsto (fun n => ‖w + z n‖) U (𝓝 l) := hl.congr' (by
    filter_upwards [hB] with n hn
    exact min_eq_left ((norm_add_le _ _).trans (by linarith [le_abs_self B])))
  let F : lp (fun _ : ℕ => ℝ) p → ℝ := fun v => (‖v‖ ^ p.toReal + ζ ^ p.toReal) ^ (p.toReal)⁻¹
  have hFc : Continuous F := by
    refine Continuous.rpow_const ?_ fun v => Or.inr (by positivity)
    exact (continuous_norm.rpow_const fun v => Or.inr hq.le).add continuous_const
  let v : ℕ → lp (fun _ : ℕ => ℝ) p := fun N => ∑ i ∈ Finset.range N, lp.single p i (w i)
  have hv : Tendsto v atTop (𝓝 w) := (lp.hasSum_single hp w).tendsto_sum_nat
  have hbound : ∀ N, |l - F (v N)| ≤ ‖w - v N‖ := by
    intro N
    have h1 := hfin (Finset.range N) (v N) fun i hi => by
      simp only [v, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [lp.single_apply_ne]
      rintro rfl; exact hi hj
    have h2 : Tendsto (fun n => ‖v N + z n‖) U (𝓝 (F (v N))) := by
      refine (h1.rpow_const (p := (p.toReal)⁻¹) (Or.inr (by positivity))).congr fun n => ?_
      exact Real.rpow_rpow_inv (norm_nonneg _) hq.ne'
    refine le_of_tendsto' (hl.sub h2).abs fun n => ?_
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    congr 1; abel
  have hlF : l = F w := by
    have h1 : Tendsto (fun N => |l - F (v N)|) atTop (𝓝 |l - F w|) :=
      (tendsto_const_nhds.sub ((hFc.tendsto w).comp hv)).abs
    have h2 : Tendsto (fun N => ‖w - v N‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := w)).sub hv).norm
    have := le_of_tendsto_of_tendsto' h1 h2 hbound
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have := hl.rpow_const (p := p.toReal) (Or.inr hq.le)
  rwa [hlF, Real.rpow_inv_rpow (by positivity) hq.ne'] at this

/-- `γ(ℓ_p) ≥ 2 ^ (1 - 1/p)` for `1 ≤ p < ∞`. -/
theorem le_gamma_lp (hp : p ≠ ∞) :
    ENNReal.ofReal (2 ^ (1 - 1 / p.toReal)) ≤ gamma (lp (fun _ : ℕ => ℝ) p) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp
  set q := p.toReal with hqdef
  refine le_gamma fun r hr D hD hrD => ?_
  obtain ⟨d₀, hd₀, hd₀r⟩ := hrD 0
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hd₀r
  have hDne : D.Nonempty := ⟨d₀, hd₀⟩
  have hrq : 2 * r ^ q < 2 ^ q := by
    have h1 : r ^ q < (2 ^ (1 - 1 / q)) ^ q := Real.rpow_lt_rpow hr0 hr hq
    rw [← Real.rpow_mul zero_le_two, sub_mul, one_mul, one_div_mul_cancel hq.ne',
      Real.rpow_sub two_pos, Real.rpow_one] at h1
    linarith
  -- the covering radius `ρ`
  let g : lp (fun _ : ℕ => ℝ) p → ℝ := fun x => Metric.infDist x D
  have hg : ∀ x, g x ≤ r := fun x => by
    obtain ⟨d, hd, h⟩ := hrD x
    exact (Metric.infDist_le_dist_of_mem hd).trans (by rwa [dist_eq_norm])
  have hgb : BddAbove (range g) := ⟨r, by rintro _ ⟨x, rfl⟩; exact hg x⟩
  set ρ := ⨆ x, g x with hρ
  have hρr : ρ ≤ r := ciSup_le hg
  have hρ0 : 0 ≤ ρ := Metric.infDist_nonneg.trans (le_ciSup hgb 0)
  have hρq : 2 * ρ ^ q < 2 ^ q :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0 hρr hq.le) zero_le_two).trans_lt hrq
  have hrc : Continuous fun t : ℝ => t ^ q := Real.continuous_rpow_const hq.le
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 < a ∧ 2 * (ρ + a) ^ q < 2 ^ q := by
    have hc : Continuous fun a : ℝ => 2 * (ρ + a) ^ q :=
      continuous_const.mul (hrc.comp (continuous_const.add continuous_id))
    have := (hc.tendsto 0).eventually_lt_const (u := 2 ^ q) (by simpa using hρq)
    obtain ⟨a, h, ha⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨a, ha, h⟩
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ 2 * (ρ + η + a) ^ q < 2 ^ q ∧
      (ρ + η) ^ q < (max (ρ - η) 0) ^ q + a ^ q := by
    have hc : Continuous fun η : ℝ => 2 * (ρ + η + a) ^ q :=
      continuous_const.mul (hrc.comp ((continuous_const.add continuous_id).add continuous_const))
    have hc1 : Continuous fun η : ℝ => (ρ + η) ^ q := hrc.comp (continuous_const.add continuous_id)
    have hc2 : Continuous fun η : ℝ => (max (ρ - η) 0) ^ q + a ^ q :=
      (hrc.comp ((continuous_const.sub continuous_id).max continuous_const)).add continuous_const
    have h1 := (hc.tendsto 0).eventually_lt_const (u := 2 ^ q) (by simpa using ha)
    have h2 := (hc1.tendsto 0).eventually_lt (hc2.tendsto 0) (by
      simpa [hρ0] using Real.rpow_pos_of_pos ha0 q)
    obtain ⟨η, ⟨h, h'⟩, hη⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨η, hη, h, h'⟩
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show ρ - η < ⨆ x, g x by linarith)
  let e : ℕ → lp (fun _ : ℕ => ℝ) p := fun n => lp.single p n a
  have he : ∀ n, ‖e n‖ = a := fun n => by
    rw [lp.norm_single (zero_lt_one.trans_le hp1.out), Real.norm_of_nonneg ha0.le]
  have hnear : ∀ n, ∃ d ∈ D, ‖x + e n - d‖ < ρ + η := fun n => by
    obtain ⟨d, hd, h⟩ := (Metric.infDist_lt_iff hDne).1
      (show Metric.infDist (x + e n) D < ρ + η by
        have : g (x + e n) ≤ ρ := le_ciSup hgb _
        exact this.trans_lt (by linarith))
    exact ⟨d, hd, by rwa [dist_eq_norm] at h⟩
  choose d hdD hd using hnear
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hez : ∀ i, Tendsto (fun n => e n i) U (𝓝 0) := fun i => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop i)] with n hn
    exact (lp.single_apply_ne (E := fun _ : ℕ => ℝ) p n a hn.ne).symm
  by_cases hcase : ∃ c ∈ D, ∀ᶠ n in (U : Filter ℕ), d n = c
  · -- one point of `D` serves infinitely many `x + e n`
    obtain ⟨c, hc, hcd⟩ := hcase
    have h1 := lp_tendsto_norm_add hp U hez (ζ := a) (by simp only [he]; exact tendsto_const_nhds)
      (x - c)
    have h2 : ‖x - c‖ ^ q + a ^ q ≤ (ρ + η) ^ q := by
      refine le_of_tendsto h1 ?_
      filter_upwards [hcd] with n hn
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
      have := (hd n).le
      rwa [hn, show x + e n - c = x - c + e n by abel] at this
    have h3 : max (ρ - η) 0 ≤ ‖x - c‖ := max_le
      (hx.le.trans ((Metric.infDist_le_dist_of_mem hc).trans (dist_eq_norm _ _).le))
      (norm_nonneg _)
    have := Real.rpow_le_rpow (le_max_right _ _) h3 hq.le
    linarith
  · -- infinitely many different points of `D` in a ball
    push Not at hcase
    have hne : ∀ m, ∀ᶠ n in (U : Filter ℕ), d n ≠ d m := fun m =>
      Ultrafilter.eventually_not.2 (by simpa using hcase (d m) (hdD m))
    let y : ℕ → lp (fun _ : ℕ => ℝ) p := fun n => d n - x
    have hy : ∀ n, ‖y n‖ ≤ ρ + η + a := fun n => by
      have h : y n = e n - (x + e n - d n) := by simp only [y]; abel
      rw [h]
      linarith [norm_sub_le (e n) (x + e n - d n), he n, (hd n).le]
    have hcoord : ∀ i, ∃ l, Tendsto (fun n => y n i) U (𝓝 l) := fun i => by
      obtain ⟨l, -, hl⟩ := exists_ultralimit (F := U) (a := fun n => y n i) (b := ρ + η + a)
        fun n => (lp.norm_apply_le_norm (zero_lt_one.trans_le hp1.out).ne' (y n) i).trans (hy n)
      exact ⟨l, hl⟩
    choose u₀ hu₀ using hcoord
    have hmem : Memℓp u₀ p := lp.memℓp_of_tendsto (l := (U : Filter ℕ)) (F := y)
      ((Metric.isBounded_closedBall (x := 0) (r := ρ + η + a)).subset (by
        rintro _ ⟨n, rfl⟩; simpa using hy n)) (tendsto_pi_nhds.2 hu₀)
    let u : lp (fun _ : ℕ => ℝ) p := ⟨u₀, hmem⟩
    let z : ℕ → lp (fun _ : ℕ => ℝ) p := fun n => y n - u
    have hz : ∀ i, Tendsto (fun n => z n i) U (𝓝 0) := fun i => by
      have := (hu₀ i).sub_const (u₀ i)
      rwa [sub_self] at this
    obtain ⟨ζ, -, hζ⟩ := exists_ultralimit (F := U) (a := fun n => ‖z n‖)
      (b := ρ + η + a + ‖u‖) fun n => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hy n])
    have h1 : ‖u‖ ^ q + ζ ^ q ≤ (ρ + η + a) ^ q := by
      refine le_of_tendsto' (lp_tendsto_norm_add hp U hz hζ u) fun n => ?_
      rw [show u + z n = y n by simp only [z]; abel]
      exact Real.rpow_le_rpow (norm_nonneg _) (hy n) hq.le
    have h2 : ∀ m, 2 ^ q ≤ ‖z m‖ ^ q + ζ ^ q := fun m => by
      have := lp_tendsto_norm_add hp U hz hζ (-z m)
      rw [norm_neg] at this
      refine ge_of_tendsto this ?_
      filter_upwards [hne m] with n hn
      refine Real.rpow_le_rpow zero_le_two ?_ hq.le
      rw [show -z m + z n = d n - d m by simp only [z, y]; abel]
      exact hD _ (hdD n) _ (hdD m) hn
    have h3 : 2 ^ q ≤ ζ ^ q + ζ ^ q :=
      ge_of_tendsto' ((hζ.rpow_const (Or.inr hq.le)).add_const _) h2
    have h4 : 0 ≤ ‖u‖ ^ q := by positivity
    linarith

/-- `ℓ_p` is separable for `1 ≤ p < ∞`. -/
theorem separableSpace_lp (hp : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) p) := by
  let s : Set (lp (fun _ : ℕ => ℝ) p) := range fun n : ℕ => lp.single p n (1 : ℝ)
  have hs : TopologicalSpace.IsSeparable
      (closure (Submodule.span ℝ s : Set (lp (fun _ : ℕ => ℝ) p))) :=
    ((countable_range _).isSeparable.span (R := ℝ)).closure
  refine TopologicalSpace.isSeparable_univ_iff.1 (hs.mono fun w _ => ?_)
  refine mem_closure_of_tendsto (lp.hasSum_single hp w) (Eventually.of_forall fun t => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have : lp.single p i (w i) = (w i) • (lp.single p i (1 : ℝ) : lp (fun _ : ℕ => ℝ) p) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end lpBound

/-- No bound below 2 holds for all separable Banach spaces: for every `c < 2` some `ℓ_p` with
`1 ≤ p < ∞` is separable and has `γ(ℓ_p) > c`. -/
theorem exists_separable_lt_gamma {c : ℝ} (hc : c < 2) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ ∞ ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) p) ∧
      ENNReal.ofReal c < gamma (lp (fun _ : ℕ => ℝ) p) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 2) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow h1 (Or.inl two_ne_zero)
  obtain ⟨n, hn⟩ := (h.eventually_const_lt hc).exists
  have hp : Fact ((1 : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞)) := ⟨by exact_mod_cast Nat.le_add_left 1 n⟩
  have hp' : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine ⟨((n + 1 : ℕ) : ℝ≥0∞), hp, hp', separableSpace_lp hp', lt_of_lt_of_le ?_ (le_gamma_lp hp')⟩
  rw [ENNReal.toReal_natCast, Nat.cast_add_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hn

end SeparablePackingConstant
