import Conjectures.BugeaudCantorSelfNormal.Conditioning
import Conjectures.BugeaudCantorSelfNormal.Domination

/-!
# Equidistribution for almost every parameter of a localized family

The conditional averages at the orbit scale are dominated by integrals over affine images of the
self-similar probability, one image for each branch. The averaged numbers of branches are bounded,
so the domination criterion applies.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace BugeaudCantorSelfNormal

variable {m : ℕ}

namespace Setup

variable {p u : Fin m → ℝ} {r : ℝ} {β ξ β' ξ' : ℝ → ℝ} {A B D κ c C α : ℝ} {L : ℕ} {γ : ℝ}
  (S : Setup p u r β ξ β' ξ' A B D κ c C α L γ)
include S

open Classical in
/-- A parameter in the interval of order `n` with the word `w`. -/
noncomputable def _root_.BugeaudCantorSelfNormal.rep (r : ℝ) (u : Fin m → ℝ) (β ξ : ℝ → ℝ) (c : ℝ)
    (n : ℕ) (ω : Code m) (w : List ℕ) : ℝ :=
  if h : ∃ s ∈ sIvl r u β c n ω, word β ξ n s = w then h.choose else 0

omit S in
lemma rep_spec {n : ℕ} {ω : Code m} {w : List ℕ} (h : w ∈ word β ξ n '' sIvl r u β c n ω) :
    rep r u β ξ c n ω w ∈ sIvl r u β c n ω ∧ word β ξ n (rep r u β ξ c n ω w) = w := by
  have h' : ∃ s ∈ sIvl r u β c n ω, word β ξ n s = w := h
  rw [rep, dite_eq_left h']
  exact h'.choose_spec

/-- The slope and the intercept of the branch `w`. -/
noncomputable def _root_.BugeaudCantorSelfNormal.aff (r : ℝ) (u : Fin m → ℝ) (β ξ β' ξ' : ℝ → ℝ)
    (c : ℝ) (n : ℕ) (ω : Code m) (w : List ℕ) : ℝ × ℝ :=
  let s := rep r u β ξ c n ω w
  let σ := β s ^ n * (ξ' s + β' s * hist β ξ n (β s) s)
  (σ * r ^ stop r u β c n ω, orb β ξ n s - σ * (s - lft r u (stop r u β c n ω) ω))

/-- The words on the interval of order `n`. -/
noncomputable def words (n : ℕ) (ω : Code m) : Finset (List ℕ) :=
  (S.family.image_finite (S.sIvl_sub n ω) n).toFinset

lemma mem_words {n : ℕ} {ω : Code m} {w : List ℕ} :
    w ∈ S.words n ω ↔ w ∈ word β ξ n '' sIvl r u β c n ω := Set.Finite.mem_toFinset _

/-- The branch measure of order `n`. -/
noncomputable def branch (n₀ n : ℕ) (ω : Code m) : Measure (ℝ × ℝ) :=
  if n₀ ≤ n then ∑ w ∈ S.words n ω, Measure.dirac (aff r u β ξ β' ξ' c n ω w) else 0

instance (n₀ n : ℕ) (ω : Code m) : IsFiniteMeasure (S.branch n₀ n ω) := by
  unfold branch; split_ifs <;> infer_instance

lemma integral_branch {n₀ n : ℕ} (hn : n₀ ≤ n) (ω : Code m) (g : ℝ × ℝ →ᵇ ℝ) :
    ∫ z, g z ∂(S.branch n₀ n ω) = ∑ w ∈ S.words n ω, g (aff r u β ξ β' ξ' c n ω w) := by
  rw [branch, ite_eq_left hn, integral_finsetSum_measure fun w _ => g.integrable _]
  simp only [integral_dirac]

lemma branch_mass_le (n₀ n : ℕ) (ω : Code m) : (S.branch n₀ n ω).real univ ≤ cnt r u β ξ c n ω := by
  by_cases hn : n₀ ≤ n
  · have h1 := S.integral_branch hn ω (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
      Finset.sum_const, nsmul_eq_mul] at h1
    rw [h1, cnt, brn, ncard_eq_toFinset_card _ (S.family.image_finite (S.sIvl_sub n ω) n)]
    rfl
  · rw [branch, ite_eq_right hn]; simp [cnt_nonneg]

/-- The largest slope. -/
noncomputable def _root_.BugeaudCantorSelfNormal.smax (A D : ℝ) : ℝ := D * (1 + (A - 1)⁻¹)

lemma smax_nonneg : 0 ≤ smax A D :=
  mul_nonneg S.family.D_nonneg (by
    have : 0 ≤ (A - 1)⁻¹ := inv_nonneg.2 (by linarith [S.family.one_lt])
    linarith)

lemma aff_mem : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω, ∀ w ∈ S.words n ω, aff r u β ξ β' ξ' c n ω w ∈
    Icc (c * r / 2 * (κ / B)) (c * smax A D) ×ˢ Icc (-(1 + smax A D)) (1 + smax A D) := by
  obtain ⟨n₀, hn₀⟩ := length_ge S.r_pos S.r_lt S.maps S.family S.c_pos S.c_lt
  refine ⟨max n₀ 1, fun n hn ω w hw => ?_⟩
  obtain ⟨hs, -⟩ := rep_spec (S.mem_words.1 hw)
  have h1 := hn₀ n ((le_max_left _ _).trans hn) ω _ hs
  have h2 := length_le S.r_pos S.r_lt S.maps S.family S.c_pos n ω hs
  have hs' := S.sIvl_sub n ω hs
  have h3 := S.family.slope_mem hs' ((le_max_right _ _).trans hn)
  have h4 := S.family.orb_mem hs' n
  unfold aff
  set s := rep r u β ξ c n ω w
  set l := r ^ stop r u β c n ω with hl
  set σ := ξ' s + β' s * hist β ξ n (β s) s
  have hl0 : 0 < l := pow_pos S.r_pos _
  have hb : 0 < β s ^ n := pow_pos (by linarith [S.family.one_lt_base hs']) n
  have hκ : 0 ≤ κ / B := div_nonneg S.family.κ_pos.le (by
    linarith [(S.family.base s hs').1, (S.family.base s hs').2, S.family.one_lt])
  have hσ : 0 ≤ σ := hκ.trans h3.1
  have hc := S.c_pos
  have hr := S.r_pos
  have hsm := S.smax_nonneg
  have h5 : 0 ≤ s - lft r u (stop r u β c n ω) ω := by linarith [hs.1]
  have h6 : s - lft r u (stop r u β c n ω) ω ≤ l := by linarith [hs.2]
  have e1 : β s ^ n * σ * l = l * β s ^ n * σ := by ring
  have h7 : l * β s ^ n * σ ≤ c * smax A D := mul_le_mul h2 h3.2 hσ hc.le
  have h8 : β s ^ n * σ * (s - lft r u (stop r u β c n ω) ω) ≤ c * smax A D := by
    refine le_trans ?_ (e1.trans_le h7); gcongr
  have h9 : 0 ≤ β s ^ n * σ * (s - lft r u (stop r u β c n ω) ω) := by positivity
  have h10 : c * smax A D ≤ smax A D := mul_le_of_le_one_left hsm S.c_lt.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (mul_le_mul h1 h3.1 hκ (by positivity)).trans_eq e1.symm
  · exact e1.trans_le h7
  · simp only; linarith [h4.1]
  · simp only; linarith [h4.2]

/-- The orbit point is close to an affine function of the tail on its branch. -/
lemma orb_sub_aff {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ω ω' : Code m,
    ∃ w ∈ S.words n ω, |orb β ξ n (code r u (splice ω (stop r u β c n ω) ω'))
      - ((aff r u β ξ β' ξ' c n ω w).1 * code r u ω' + (aff r u β ξ β' ξ' c n ω w).2)| ≤ ε := by
  have hA := S.family.one_lt
  obtain ⟨δ, hδ, h1⟩ := S.family.affine_approx hε
  obtain ⟨n₁, hn₁⟩ := pow_ratio S.r_pos S.r_lt S.maps S.family S.c_pos S.c_lt hδ
  have h2 : Tendsto (fun n : ℕ => (A⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hA)
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (h2.eventually (gt_mem_nhds hδ))
  refine ⟨max n₁ n₂, fun n hn ω ω' => ?_⟩
  set z := splice ω (stop r u β c n ω) ω' with hz
  have hzI : code r u z ∈ sIvl r u β c n ω := by
    have h3 : sIvl r u β c n z = sIvl r u β c n ω := (S.det_sIvl n).splice ω ω'
    rw [← h3]; exact code_mem_ivl S.r_pos S.r_lt S.maps _ z
  have hw : word β ξ n (code r u z) ∈ word β ξ n '' sIvl r u β c n ω := mem_image_of_mem _ hzI
  refine ⟨_, S.mem_words.2 hw, ?_⟩
  obtain ⟨hs, hsw⟩ := rep_spec hw
  unfold aff
  set s := rep r u β ξ c n ω (word β ξ n (code r u z))
  have h4 := length_le S.r_pos S.r_lt S.maps S.family S.c_pos n ω hs
  have h5 := length_le' S.r_pos S.r_lt S.maps S.family S.c_pos S.c_lt n ω
  have h6 : |code r u z - s| ≤ r ^ stop r u β c n ω :=
    abs_le.2 ⟨by linarith [hzI.1, hs.2], by linarith [hzI.2, hs.1]⟩
  have hsub := S.sIvl_sub n ω
  have h7 := h1 _ (hsub hzI) _ (hsub hs) n hsw.symm
    (h6.trans (h5.trans (hn₂ n ((le_max_right _ _).trans hn)).le))
    (hn₁ n ((le_max_left _ _).trans hn) ω _ hzI _ hs)
  have hb : 0 < β s ^ n := pow_pos (by linarith [S.family.one_lt_base (hsub hs)]) n
  have h8 : β s ^ n * |code r u z - s| ≤ 1 := by
    refine le_trans ?_ (h4.trans S.c_lt.le)
    rw [mul_comm]; gcongr
  have h9 : code r u z = lft r u (stop r u β c n ω) ω + r ^ stop r u β c n ω * code r u ω' := by
    rw [hz, code_splice S.r_pos S.r_lt]; rfl
  refine le_trans (le_of_eq ?_) (h7.trans (mul_le_of_le_one_right hε.le h8))
  congr 1
  rw [h9]
  ring

variable [IsProbabilityMeasure (ssLaw p r u)]

/-- Domination of the conditional averages by the branches. -/
lemma cavg_le_branch {g : ℝ →ᵇ ℝ} (hg : ∀ x, 0 ≤ g x) (n₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ ω : Code m, cavg p (stop r u β c n) (obs r u β ξ g n) ω
      ≤ ∫ z, affAvg (ssLaw p r u) g z ∂(S.branch n₀ n ω) + ε := by
  have hP := S.weights.isProbabilityMeasure_code
  obtain ⟨n₁, hn₁⟩ := S.aff_mem
  set R := 1 + (1 + smax A D) + (1 + smax A D) with hR
  have hsm := S.smax_nonneg
  obtain ⟨δ, hδ, hgu⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
      (s := Icc (-R) R)) ε hε
  obtain ⟨n₂, hn₂⟩ := S.orb_sub_aff hδ
  refine ⟨max n₀ (max n₁ n₂), fun n hn ω => ?_⟩
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  rw [S.integral_branch hn0]
  set a := aff r u β ξ β' ξ' c n ω with ha
  have hcm : Measurable (code r u) := measurable_code r u
  have hgi : ∀ w, Integrable (fun ω' => g ((a w).1 * code r u ω' + (a w).2)) (codeLaw p) :=
    fun w => Integrable.of_bound (g.continuous.measurable.comp
      ((hcm.const_mul _).add_const _)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω' => g.norm_coe_le_norm _)
  have h1 : ∀ w, affAvg (ssLaw p r u) g (a w)
      = ∫ ω', g ((a w).1 * code r u ω' + (a w).2) ∂(codeLaw p) := fun w => by
    rw [affAvg_apply]
    exact integral_map hcm.aemeasurable (f := fun y => g ((a w).1 * y + (a w).2))
      (g.continuous.comp (by fun_prop)).aestronglyMeasurable
  simp only [h1]
  rw [← integral_finsetSum _ fun w _ => hgi w]
  have h2 : ∫ ω', (∑ w ∈ S.words n ω, g ((a w).1 * code r u ω' + (a w).2) + ε) ∂(codeLaw p)
      = ∫ ω', ∑ w ∈ S.words n ω, g ((a w).1 * code r u ω' + (a w).2) ∂(codeLaw p) + ε := by
    rw [integral_add (integrable_finsetSum _ fun w _ => hgi w) (integrable_const _)]
    simp
  rw [← h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω' => hg _)
    ((integrable_finsetSum _ fun w _ => hgi w).add (integrable_const _))
    (ae_of_all _ fun ω' => ?_)
  obtain ⟨w, hw, h3⟩ := hn₂ n hn2 ω ω'
  have h4 := hn₁ n hn1 ω w hw
  have h5 := code_mem S.r_pos S.r_lt u S.maps ω'
  have hsub := S.family.orb_mem (code_mem S.r_pos S.r_lt u S.maps
    (splice ω (stop r u β c n ω) ω')) n
  have hx0 : 0 ≤ (a w).1 := by
    refine le_trans ?_ h4.1.1
    have hx := code_mem S.r_pos S.r_lt u S.maps ω'
    have := S.family.base _ hx
    have := S.family.one_lt
    have := S.family.κ_pos
    have := S.c_pos
    have := S.r_pos
    have : 0 ≤ B := by linarith [this, (S.family.base _ hx).1, (S.family.base _ hx).2]
    positivity
  have hx1 : (a w).1 ≤ smax A D := h4.1.2.trans (mul_le_of_le_one_left hsm S.c_lt.le)
  have h6 : 0 ≤ (a w).1 * code r u ω' := mul_nonneg hx0 h5.1
  have h7 : (a w).1 * code r u ω' ≤ smax A D :=
    (mul_le_of_le_one_right hx0 h5.2).trans hx1
  have h8 := hgu (orb β ξ n (code r u (splice ω (stop r u β c n ω) ω')))
    ⟨by rw [hR]; linarith [hsub.1], by rw [hR]; linarith [hsub.2]⟩
    ((a w).1 * code r u ω' + (a w).2)
    ⟨by rw [hR]; linarith [h4.2.1], by rw [hR]; linarith [h4.2.2]⟩ h3
  have h9 := Finset.single_le_sum (f := fun w => g ((a w).1 * code r u ω' + (a w).2))
    (fun w _ => hg _) hw
  have h10 := (le_abs_self _).trans h8
  change g (orb β ξ n _) ≤ _
  linarith

/-- **Equidistribution for almost every parameter of a localized family.** -/
theorem ae_equidistributes (hSh : ShmerkinConvolution) (hm : 2 ≤ m) (hu : Function.Injective u)
    (hsep : ExpSep r u)
    (hirr : ∀ᵐ ω ∂(codeLaw p), Irrational (Real.log (β (code r u ω)) / Real.log r)) :
    ∀ᵐ ω ∂(codeLaw p),
      Equidistributes (fun n => orb β ξ n (code r u ω)) (parry (β (code r u ω))) := by
  obtain ⟨n₀, hn₀⟩ := S.aff_mem
  filter_upwards [hirr, S.ae_forall_tendsto_obs, S.ae_bounded_cnt] with ω hω1 hω2 ⟨M, hM⟩
  have hy := code_mem S.r_pos S.r_lt u S.maps ω
  have hby := S.family.base _ hy
  have hA := S.family.one_lt
  have hB : 0 < B := by linarith [hby.1, hby.2]
  have hsm := S.smax_nonneg
  have hc := S.c_pos
  have hr := S.r_pos
  have hκ := S.family.κ_pos
  have hle : c * r / 2 * (κ / B) ≤ c * smax A D := by
    obtain ⟨w, hw⟩ : (S.words (max n₀ 0) ω).Nonempty := by
      obtain ⟨y, hy⟩ := S.sIvl_nonempty (max n₀ 0) ω
      exact ⟨_, S.mem_words.2 (mem_image_of_mem _ hy)⟩
    have h := (hn₀ _ (le_max_left _ _) ω w hw).1
    exact h.1.trans h.2
  refine equidistributes_of_domination hSh S.weights hm hu S.r_pos S.r_lt hsep
    (S.family.one_lt_base hy) hω1 (x₀ := ξ (code r u ω)) (q := fun n => S.branch n₀ n ω)
    (a₀ := c * r / 2 * (κ / B)) (a₁ := c * smax A D) (T₀ := 1 + smax A D) (by positivity) hle
    (by positivity) (fun n => ?_) (M := M) (fun N => ?_) fun g hg => ?_
  · unfold branch
    split_ifs with hn
    · rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [Measure.dirac_apply' _ (measurableSet_Icc.prod measurableSet_Icc).compl]
      exact indicator_of_notMem (Set.notMem_compl_iff.2 (hn₀ n hn ω w hw)) _
    · rfl
  · exact (avg_mono fun n _ => S.branch_mass_le n₀ n ω).trans (hM N)
  · set X : ℕ → ℝ := fun n => obs r u β ξ g n ω
    set Z : ℕ → ℝ := fun n => cavg p (stop r u β c n) (obs r u β ξ g n) ω
    set Q : ℕ → ℝ := fun n => ∫ z, affAvg (ssLaw p r u) g z ∂(S.branch n₀ n ω)
    have h1 : Tendsto (fun n => max 0 (Z n - Q n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := S.cavg_le_branch hg n₀ (half_pos hε)
      refine ⟨n₁, fun n hn => ?_⟩
      have h2 := hn₁ n hn ω
      rw [dist_zero_right, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_lt hε (by simp only [Z, Q]; linarith)
    refine ⟨fun N => avg (fun n => X n - Z n) N + avg (fun n => max 0 (Z n - Q n)) N, ?_,
      fun N => ?_⟩
    · simpa using (hω2 g).add (tendsto_avg h1)
    · have h3 : avg X N ≤ avg (fun n => Q n + (X n - Z n) + max 0 (Z n - Q n)) N :=
        avg_mono fun n _ => by linarith [le_max_right 0 (Z n - Q n)]
      rw [avg_add, avg_add] at h3
      rw [← add_assoc]
      exact h3

end Setup

end BugeaudCantorSelfNormal
