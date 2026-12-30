import Conjectures.SeparablePackingConstant.Engine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The property (S)

Proposition 4.1 of `PROOF.md`, and Lemma 3 with Section 3 of `LATTICE.md`.
-/

namespace SeparablePackingConstant

open Set Filter Topology L1SumsPackingConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sequence `v` in the unit ball satisfies property (S) with gain `δ`. -/
def IsSpread (δ : ℝ) (v : ℕ → X) : Prop :=
  (∀ j, ‖v j‖ ≤ 1) ∧ ∀ (q : X) (ς : ℝ), IsSign ς →
    1 + δ ≤ liminf (fun k => liminf (fun j => ‖q + (ς / 2) • v k + v j‖) atTop) atTop

/-- Property (S) of Section 4: some `δ ∈ (0, 1/2]` and some sequence satisfy `IsSpread`. -/
def PropertyS (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ v : ℕ → X, IsSpread δ v

theorem le_liminf_iff_of_bdd {f : ℕ → ℝ} {B a : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ B) :
    a ≤ liminf f atTop ↔ ∀ b < a, ∀ᶠ n in atTop, b < f n :=
  le_liminf_iff (isBoundedUnder_of ⟨B, fun n => (hf n).2⟩).isCoboundedUnder_ge
    (isBoundedUnder_of ⟨0, fun n => (hf n).1⟩)

theorem liminf_mem {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ B) :
    0 ≤ liminf f atTop ∧ liminf f atTop ≤ B := by
  constructor
  · rw [le_liminf_iff_of_bdd hf]
    exact fun b hb => Eventually.of_forall fun n => hb.trans_le (hf n).1
  · by_contra! h
    obtain ⟨n, hn⟩ := ((le_liminf_iff_of_bdd hf).1 le_rfl B h).exists
    exact absurd (hf n).2 (not_le.2 hn)

omit [NormedSpace ℝ X] in
theorem norm_bdd {v : ℕ → X} (hv : ∀ j, ‖v j‖ ≤ 1) (p : X) (j : ℕ) :
    0 ≤ ‖p + v j‖ ∧ ‖p + v j‖ ≤ ‖p‖ + 1 :=
  ⟨norm_nonneg _, (norm_add_le _ _).trans (by linarith [hv j])⟩

theorem norm_half_le {v : ℕ → X} (hv : ∀ j, ‖v j‖ ≤ 1) (q : X) {ς : ℝ} (hς : IsSign ς) (k : ℕ) :
    ‖q + (ς / 2) • v k‖ ≤ ‖q‖ + 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, hς.abs, abs_two]
  linarith [hv k, norm_nonneg (v k)]

/-- Property (S) written with "for all large `k`, for all large `j`". -/
theorem isSpread_iff {δ : ℝ} {v : ℕ → X} : IsSpread δ v ↔ (∀ j, ‖v j‖ ≤ 1) ∧
    ∀ (q : X) (ς : ℝ), IsSign ς → ∀ b < 1 + δ, ∀ᶠ k in atTop, ∀ᶠ j in atTop,
      b < ‖q + (ς / 2) • v k + v j‖ := by
  refine and_congr_right fun hv => forall_congr' fun q => forall_congr' fun ς =>
    forall_congr' fun hς => ?_
  have hin : ∀ k, 0 ≤ liminf (fun j => ‖q + (ς / 2) • v k + v j‖) atTop ∧
      liminf (fun j => ‖q + (ς / 2) • v k + v j‖) atTop ≤ ‖q‖ + 2 := fun k =>
    liminf_mem fun j => ⟨norm_nonneg _, by
      linarith [(norm_bdd hv (q + (ς / 2) • v k) j).2, norm_half_le hv q hς k]⟩
  rw [le_liminf_iff_of_bdd hin]
  constructor
  · intro h b hb
    obtain ⟨b', hb', hb''⟩ := exists_between hb
    filter_upwards [h b' hb''] with k hk
    exact (le_liminf_iff_of_bdd (norm_bdd hv _)).1 hk.le b hb'
  · intro h b hb
    obtain ⟨b', hb', hb''⟩ := exists_between hb
    filter_upwards [h b' hb''] with k hk
    refine hb'.trans_le ((le_liminf_iff_of_bdd (norm_bdd hv _)).2 fun c hc => ?_)
    filter_upwards [hk] with j hj using hc.trans hj

theorem IsSpread.comp {δ : ℝ} {v : ℕ → X} (h : IsSpread δ v) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsSpread δ (v ∘ φ) := by
  rw [isSpread_iff] at h ⊢
  refine ⟨fun j => h.1 _, fun q ς hς b hb => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (h.2 q ς hς b hb)] with k hk
  exact hφ.tendsto_atTop.eventually hk

omit [NormedSpace ℝ X] in
/-- By separability a subsequence has limits `λ(q) = lim ‖q + v_j‖` for all `q`. -/
theorem exists_limit_subseq [TopologicalSpace.SeparableSpace X] {v : ℕ → X}
    (hv : ∀ j, ‖v j‖ ≤ 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l : X → ℝ,
      ∀ q, Tendsto (fun j => ‖q + v (φ j)‖) atTop (𝓝 (l q)) := by
  have hl : ∀ q, ∃ l, Tendsto (fun j => ‖q + v j‖) (hyperfilter ℕ) (𝓝 l) := by
    intro q
    obtain ⟨l, -, hle⟩ := isCompact_iff_ultrafilter_le_nhds.1
      (isCompact_Icc (a := (0 : ℝ)) (b := ‖q‖ + 1)) ((hyperfilter ℕ).map fun j => ‖q + v j‖) (by
        rw [le_principal_iff]
        exact Filter.Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) (norm_bdd hv q))
    exact ⟨l, hle⟩
  choose l hl using hl
  have hlip : ∀ p q, |l p - l q| ≤ ‖p - q‖ := fun p q =>
    le_of_tendsto ((hl p).sub (hl q)).abs (Eventually.of_forall fun j => by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
      rw [add_sub_add_right_eq_sub])
  let d := TopologicalSpace.denseSeq X
  have hev : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ i < n, |‖d i + v j‖ - l (d i)| < 1 / ((n : ℝ) + 1) := by
    intro n
    refine Frequently.filter_mono (f := (hyperfilter ℕ : Filter ℕ)) ?_ Nat.hyperfilter_le_atTop
    refine Eventually.frequently ?_
    refine (eventually_all_finite (finite_Iio n)).2 fun i _ => ?_
    exact (Metric.tendsto_nhds.1 (hl (d i))) _ (by positivity)
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently hev
  refine ⟨φ, hφ, l, fun q => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt q
    (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  refine ⟨max N (i + 1), fun n hn => ?_⟩
  have h1 := h n i (by omega)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    gcongr
  have h3 := hlip q (d i)
  have h4 : |‖q + v (φ n)‖ - ‖d i + v (φ n)‖| ≤ ‖q - d i‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_add_right_eq_sub]
  rw [dist_eq_norm] at hi
  rw [Real.dist_eq]
  rw [abs_le] at h3 h4
  rw [abs_lt] at h1 ⊢
  constructor <;> linarith

section limit

variable {v : ℕ → X} {l : X → ℝ}

omit [NormedSpace ℝ X] in
theorem limit_lipschitz (hl : ∀ q, Tendsto (fun j => ‖q + v j‖) atTop (𝓝 (l q))) (p q : X) :
    |l p - l q| ≤ ‖p - q‖ :=
  le_of_tendsto ((hl p).sub (hl q)).abs (Eventually.of_forall fun j => by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_add_right_eq_sub])

omit [NormedSpace ℝ X] in
theorem le_limit (hv : ∀ j, ‖v j‖ ≤ 1)
    (hl : ∀ q, Tendsto (fun j => ‖q + v j‖) atTop (𝓝 (l q))) (q : X) : ‖q‖ - 1 ≤ l q :=
  ge_of_tendsto (hl q) (Eventually.of_forall fun j => by
    have := norm_sub_le (q + v j) (v j)
    rw [add_sub_cancel_right] at this
    linarith [hv j])

/-- Pointwise lower bounds for 1-Lipschitz functions are uniform on bounded parts of
finite-dimensional subspaces. -/
theorem eventually_ball {Y : Submodule ℝ X} [FiniteDimensional ℝ Y] {F : ℕ → X → ℝ} {G : X → ℝ}
    (hF : ∀ j p q, |F j p - F j q| ≤ ‖p - q‖) (hG : ∀ p q, |G p - G q| ≤ ‖p - q‖)
    (h : ∀ p, ∀ e > 0, ∀ᶠ j in atTop, G p - e ≤ F j p) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ p ∈ Y, ‖p‖ ≤ r → G p - η ≤ F j p := by
  have := FiniteDimensional.proper ℝ Y
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Y) r)
    (show 0 < η / 3 by positivity)
  have h1 : ∀ᶠ j in atTop, ∀ p ∈ t, G p - η / 3 ≤ F j p :=
    ht.eventually_all.2 fun p _ => h p _ (by positivity)
  filter_upwards [h1] with j hj p hp hpr
  obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov (show (⟨p, hp⟩ : Y) ∈ _ by simpa using hpr))
  rw [Metric.mem_ball, dist_eq_norm] at hpz
  have hpz' : ‖p - z‖ < η / 3 := hpz
  have h2 := abs_le.1 ((hF j p z).trans hpz'.le)
  have h3 := abs_le.1 ((hG p z).trans hpz'.le)
  linarith [hj z hz]

/-- The set of admissible displacements for a finite-dimensional subspace `Y`. -/
def goodDisp (l : X → ℝ) (δ : ℝ) (Y : Submodule ℝ X) : Set X :=
  {u | ‖u‖ ≤ 1 ∧ (∀ q ∈ Y, ∀ ς, IsSign ς → 1 + δ - δ / 4 ≤ l (q + (ς / 2) • u)) ∧
    ∀ p ∈ Y, ‖p‖ ≤ 3 → l p - δ / 4 ≤ ‖p + u‖}

theorem goodDisp_nonempty (hv : ∀ j, ‖v j‖ ≤ 1)
    (hl : ∀ q, Tendsto (fun j => ‖q + v j‖) atTop (𝓝 (l q))) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2)
    (hS : ∀ q ς, IsSign ς → ∀ b < 1 + δ, ∀ᶠ k in atTop, b ≤ l (q + (ς / 2) • v k))
    (Y : Submodule ℝ X) [FiniteDimensional ℝ Y] : (goodDisp l δ Y).Nonempty := by
  have hη : 0 < δ / 4 := by positivity
  have key : ∀ ς, IsSign ς → ∀ᶠ j in atTop, ∀ q ∈ Y, ‖q‖ ≤ 3 →
      1 + δ - δ / 4 ≤ l (q + (ς / 2) • v j) := fun ς hς =>
    eventually_ball (F := fun j q => l (q + (ς / 2) • v j)) (G := fun _ => 1 + δ)
      (fun j p q => by
        have := limit_lipschitz hl (p + (ς / 2) • v j) (q + (ς / 2) • v j)
        rwa [add_sub_add_right_eq_sub] at this)
      (fun p q => by simp) (fun p e he => hS p ς hς _ (by linarith)) 3 hη
  have key2 := eventually_ball (Y := Y) (F := fun j q => ‖q + v j‖) (G := l)
    (fun j p q => by
      have := abs_norm_sub_norm_le (p + v j) (q + v j)
      rwa [add_sub_add_right_eq_sub] at this)
    (limit_lipschitz hl) (fun p e he =>
      ((hl p).eventually (lt_mem_nhds (show l p - e < l p by linarith))).mono fun _ h => h.le) 3 hη
  obtain ⟨j, h1, h2, h3⟩ := ((key 1 (Or.inl rfl)).and
    ((key (-1) (Or.inr rfl)).and key2)).exists
  refine ⟨v j, hv j, fun q hq ς hς => ?_, h3⟩
  by_cases hq3 : ‖q‖ ≤ 3
  · rcases hς with rfl | rfl
    exacts [h1 q hq hq3, h2 q hq hq3]
  · have h4 := le_limit hv hl (q + (ς / 2) • v j)
    have h5 : ‖(ς / 2) • v j‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, hς.abs, abs_two]; linarith [hv j]
    have h6 := norm_sub_le (q + (ς / 2) • v j) ((ς / 2) • v j)
    rw [add_sub_cancel_right] at h6
    linarith [not_le.1 hq3]

theorem goodDisp_conflict {δ : ℝ} (hδ2 : δ ≤ 1 / 2) {Y Y' : Submodule ℝ X} (hYY' : Y ≤ Y')
    {u w : X} (hw : w ∈ goodDisp l δ Y) (hwY' : w ∈ Y') (hu : u ∈ goodDisp l δ Y') {q : X}
    (hq : q ∈ Y) {ς : ℝ} (hς : IsSign ς) : 1 + δ / 2 ≤ ‖q + (ς / 2) • w + u‖ := by
  by_cases h3 : ‖q + (ς / 2) • w‖ ≤ 3
  · have h1 := hu.2.2 _ (add_mem (hYY' hq) (Y'.smul_mem _ hwY')) h3
    have h2 := hw.2.1 q hq ς hς
    linarith
  · have h1 := norm_sub_le (q + (ς / 2) • w + u) u
    rw [add_sub_cancel_right] at h1
    linarith [hu.1, not_le.1 h3]

end limit

theorem finiteDimensional_stage (Ys : Submodule ℝ X) [FiniteDimensional ℝ Ys] (x u : ℕ → X)
    (α : ℕ) : FiniteDimensional ℝ (stage Ys x u α) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (x '' Iic α ∪ u '' Iio α)) :=
    FiniteDimensional.span_of_finite ℝ
      (((finite_Iic α).image x).union ((finite_Iio α).image u))
  exact Submodule.finiteDimensional_sup _ _

/-- **Proposition 4.1.** If `X` is separable and (S) holds with gain `δ`, then
`γ(X) ≤ 2 - δ / 4`. -/
theorem proposition_4_1 [TopologicalSpace.SeparableSpace X] {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) {v : ℕ → X} (hS : IsSpread δ v) :
    gamma X ≤ ENNReal.ofReal (2 - δ / 4) := by
  obtain ⟨φ, hφ, l, hl⟩ := exists_limit_subseq hS.1
  have hS' := isSpread_iff.1 (hS.comp hφ)
  refine gamma_le_of_choice (TopologicalSpace.denseRange_denseSeq X) ⊥
    (fun Y => FiniteDimensional ℝ Y) (fun α u => finiteDimensional_stage _ _ _ _)
    (goodDisp l δ) (by positivity) (by linarith) ?_ (fun _ _ u hu => hu.1) ?_
  · intro Y hY
    refine goodDisp_nonempty hS'.1 hl hδ hδ2 (fun q ς hς b hb => ?_) Y
    filter_upwards [hS'.2 q ς hς b hb] with k hk
    exact ge_of_tendsto (hl _) (hk.mono fun _ h => h.le)
  · intro Y Y' _ _ hYY' w hw hwY' u hu q hq ς hς
    have := goodDisp_conflict hδ2 hYY' hw hwY' hu hq hς
    linarith

/-- **Lemma 3 of `LATTICE.md`.** -/
theorem lattice_lemma_3 [TopologicalSpace.SeparableSpace X] {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) {v : ℕ → X} (hS : IsSpread δ v) :
    ∃ (w : ℕ → X) (l : X → ℝ), (∀ j, ‖w j‖ ≤ 1) ∧
      (∀ q, Tendsto (fun j => ‖q + w j‖) atTop (𝓝 (l q))) ∧ (∀ q, 16 / 17 ≤ l q) ∧
      ∀ q ς, IsSign ς → 1 + δ / 2 ≤ liminf (fun k => l (q + (ς / 2) • w k)) atTop := by
  obtain ⟨φ, hφ, l, hl⟩ := exists_limit_subseq hS.1
  obtain ⟨hv, hS'⟩ := isSpread_iff.1 (hS.comp hφ)
  set v' := v ∘ φ with hv'
  change ∀ q, Tendsto (fun j => ‖q + v' j‖) atTop (𝓝 (l q)) at hl
  have hl0 : ∀ q, 0 ≤ l q := fun q =>
    ge_of_tendsto (hl q) (Eventually.of_forall fun j => norm_nonneg _)
  have hbdd : BddBelow (range l) := ⟨0, by rintro _ ⟨q, rfl⟩; exact hl0 q⟩
  set ρ := sInf (range l) with hρ
  have hρ1 : ρ ≤ 1 := (csInf_le hbdd ⟨0, rfl⟩).trans
    (le_of_tendsto (hl 0) (Eventually.of_forall fun j => by simpa using hv j))
  have hρ2 : 2 / 3 ≤ ρ := by
    by_contra! hlt
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (range_nonempty l) hlt
    have h1 : ∀ᶠ j in atTop, ‖q + v' j‖ < 2 / 3 := (hl q).eventually (gt_mem_nhds hq)
    obtain ⟨k, hk, hk'⟩ := ((hS' ((3 / 2 : ℝ) • q) 1 (Or.inl rfl) 1 (by linarith)).and h1).exists
    obtain ⟨j, hj, hj'⟩ := (hk.and h1).exists
    have e : (3 / 2 : ℝ) • q + ((1 : ℝ) / 2) • v' k + v' j =
        (1 / 2 : ℝ) • (q + v' k) + (q + v' j) := by module
    rw [e] at hj
    have h2 := norm_add_le ((1 / 2 : ℝ) • (q + v' k)) (q + v' j)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
    linarith
  set η := δ / 8 with hη
  have hη0 : 0 < η := by positivity
  set m := ρ * (1 + η) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 + η := by rw [hm]; nlinarith
  obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := exists_lt_of_csInf_lt (range_nonempty l)
    (show sInf (range l) < m by rw [← hρ, hm]; nlinarith)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hl q₀).eventually (gt_mem_nhds hq₀))
  have hlim : ∀ q, Tendsto (fun j => ‖q + m⁻¹ • (q₀ + v' (j + J))‖) atTop
      (𝓝 (m⁻¹ * l (m • q + q₀))) := by
    intro q
    have h1 := ((hl (m • q + q₀)).comp (tendsto_add_atTop_nat J)).const_mul m⁻¹
    refine h1.congr fun j => ?_
    have e : q + m⁻¹ • (q₀ + v' (j + J)) = m⁻¹ • (m • q + q₀ + v' (j + J)) := by
      rw [add_assoc, smul_add m⁻¹ (m • q), smul_smul, inv_mul_cancel₀ hm0.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  have hw1 : ∀ j, ‖m⁻¹ • (q₀ + v' (j + J))‖ ≤ 1 := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm0, mul_one]
    exact (hJ _ (by omega)).le
  refine ⟨fun j => m⁻¹ • (q₀ + v' (j + J)), fun q => m⁻¹ * l (m • q + q₀), hw1, hlim, ?_, ?_⟩
  · intro q
    have h1 : ρ ≤ l (m • q + q₀) := csInf_le hbdd ⟨_, rfl⟩
    change 16 / 17 ≤ m⁻¹ * l (m • q + q₀)
    rw [inv_mul_eq_div, le_div_iff₀ hm0, hm]
    nlinarith
  · intro q ς hς
    have hb : ∀ k, 0 ≤ m⁻¹ * l (m • (q + (ς / 2) • m⁻¹ • (q₀ + v' (k + J))) + q₀) ∧
        m⁻¹ * l (m • (q + (ς / 2) • m⁻¹ • (q₀ + v' (k + J))) + q₀) ≤ ‖q‖ + 1 + 1 := by
      intro k
      refine ⟨by have := hl0 (m • (q + (ς / 2) • m⁻¹ • (q₀ + v' (k + J))) + q₀); positivity, ?_⟩
      refine le_of_tendsto (hlim _) (Eventually.of_forall fun j => ?_)
      exact ((norm_bdd hw1 _ j).2).trans (by gcongr; exact norm_half_le hw1 q hς k)
    rw [le_liminf_iff_of_bdd hb]
    intro b hb1
    have hb2 : b * m < 1 + δ := by
      rcases le_or_gt b 0 with h | h
      · nlinarith
      · calc b * m ≤ b * (1 + η) := by gcongr
          _ < (1 + δ / 2) * (1 + η) := by gcongr
          _ ≤ 1 + δ := by rw [hη]; nlinarith
    obtain ⟨b', hb', hb''⟩ := exists_between hb2
    filter_upwards [(tendsto_add_atTop_nat J).eventually
      (hS' (m • q + (ς / 2) • q₀ + q₀) ς hς b' hb'')] with k hk
    have e : m • (q + (ς / 2) • m⁻¹ • (q₀ + v' (k + J))) + q₀ =
        m • q + (ς / 2) • q₀ + q₀ + (ς / 2) • v' (k + J) := by
      rw [smul_add m, smul_comm m, smul_smul m, mul_inv_cancel₀ hm0.ne', one_smul]; module
    rw [e, inv_mul_eq_div, lt_div_iff₀ hm0]
    exact hb'.trans_le (ge_of_tendsto (hl _) (hk.mono fun _ h => h.le))

/-- **Section 3 of `LATTICE.md`.** If `X` is separable and (S) holds with gain `δ`, then
`γ*(X) ≤ 2 - δ / 16`. -/
theorem gammaStar_le_of_isSpread [TopologicalSpace.SeparableSpace X] {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) {v : ℕ → X} (hS : IsSpread δ v) :
    gammaStar X ≤ ENNReal.ofReal (2 - δ / 16) := by
  obtain ⟨w, l, hw, hl, hl1, hl2⟩ := lattice_lemma_3 hδ hδ2 hS
  have hb : ∀ q ς, IsSign ς → ∀ k, 0 ≤ l (q + (ς / 2) • w k) ∧ l (q + (ς / 2) • w k) ≤ ‖q‖ + 2 := by
    intro q ς hς k
    refine ⟨by linarith [hl1 (q + (ς / 2) • w k)], ?_⟩
    refine le_of_tendsto (hl _) (Eventually.of_forall fun j => ?_)
    linarith [(norm_bdd hw (q + (ς / 2) • w k) j).2, norm_half_le hw q hς k]
  refine gammaStar_le_of_choice (TopologicalSpace.denseRange_denseSeq X) ⊥
    (fun Y => FiniteDimensional ℝ Y) (fun α u => finiteDimensional_stage _ _ _ _)
    (goodDisp l (δ / 2)) (by positivity) (by linarith) ?_ (fun _ _ u hu => hu.1) ?_ ?_
  · intro Y hY
    refine goodDisp_nonempty hw hl (by positivity) (by linarith) (fun q ς hς b hb1 => ?_) Y
    exact ((le_liminf_iff_of_bdd (hb q ς hς)).1 (hl2 q ς hς) b hb1).mono fun _ h => h.le
  · intro Y _ u hu q hq
    by_cases h3 : ‖q‖ ≤ 3
    · have := hu.2.2 q hq h3
      linarith [hl1 q]
    · have h1 := norm_sub_le (q + u) u
      rw [add_sub_cancel_right] at h1
      linarith [hu.1, not_le.1 h3]
  · intro Y Y' _ _ hYY' w' hw' hwY' u hu q hq ς hς
    have := goodDisp_conflict (by linarith) hYY' hw' hwY' hu hq hς
    linarith

end SeparablePackingConstant
