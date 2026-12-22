import Conjectures.SphereFiveSplit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Local constancy along two smooth families
-/

open MeasureTheory Set Topology Filter

namespace SphereFive

/-- An increasing curve meets a null set in a null set of times. -/
theorem null_curve {P P' : ℝ → ℝ} {a c : ℝ} (hP : ∀ t ∈ Icc a c, HasDerivAt P (P' t) t)
    (h0 : ∀ t ∈ Icc a c, 0 < P' t) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ t, t ∈ Icc a c → P t ∉ N := by
  have hc : ContinuousOn P (Icc a c) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn P (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a c) hc fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hP t (Ioo_subset_Icc_self ht)).deriv]
    exact h0 t (Ioo_subset_Icc_self ht)
  let M := toMeasurable volume N
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : volume M = 0 := (measure_toMeasurable N).trans hN
  have hS : MeasurableSet (Icc a c ∩ P ⁻¹' M) := by
    have h := measurableSet_Icc.subtype_image (hc.domRestrict.measurable hM)
    convert h using 1
    ext t
    simp [and_comm]
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun t ht => ((hP t ht.1).differentiableAt.hasDerivAt).hasDerivWithinAt)
    (hmono.injOn.mono inter_subset_left) (fun _ => 1)
  rw [setLIntegral_one, measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) hM0] at h1
  simp only [mul_one] at h1
  have hme : Measurable fun t => ENNReal.ofReal |deriv P t| :=
    ENNReal.measurable_ofReal.comp (measurable_deriv P).norm
  rw [eq_comm, setLIntegral_eq_zero_iff hS hme] at h1
  filter_upwards [h1] with t ht hi hN
  have h2 := ht ⟨hi, subset_toMeasurable _ _ hN⟩
  rw [ENNReal.ofReal_eq_zero, (hP t hi).deriv] at h2
  exact absurd h2 (not_le.mpr (abs_pos.mpr (h0 t hi).ne'))

theorem slice_deriv {P : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hP : ContDiffAt ℝ 2 P p) :
    HasDerivAt (fun t => P (p.1, t)) (fderiv ℝ P p (0, 1)) p.2 :=
  (hP.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem lip_first {f : ℝ × ℝ → ℝ} {t₀ : ℝ} (hf : ContDiffAt ℝ 1 f (0, t₀)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t₀), |f p-f (0, p.2)| ≤ C*|p.1| := by
  obtain ⟨C, S, hS, hC⟩ := hf.exists_lipschitzOnWith
  have h : Tendsto (fun p : ℝ × ℝ => ((0:ℝ), p.2)) (𝓝 (0, t₀)) (𝓝 (0, t₀)) := by
    have : Continuous fun p : ℝ × ℝ => ((0:ℝ), p.2) := by fun_prop
    exact this.tendsto' _ _ rfl
  refine ⟨C, C.2, ?_⟩
  filter_upwards [hS, h hS] with p h1 h2
  have h3 := hC.dist_le_mul p h1 _ h2
  rw [Real.dist_eq] at h3
  refine h3.trans_eq ?_
  rw [Prod.dist_eq]; simp

theorem local_const_pos {H : ℝ → ℝ} (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1)
    {P Q : ℝ × ℝ → ℝ} {M : ℝ → ℝ} {t₀ lam mu : ℝ}
    (hP : ContDiffAt ℝ 2 P (0, t₀)) (hQ : ContDiffAt ℝ 2 Q (0, t₀))
    (hPM : ∀ᶠ t in 𝓝 t₀, P (0, t) = M t) (hQM : ∀ᶠ t in 𝓝 t₀, Q (0, t) = M t)
    (hM : HasDerivAt M mu t₀) (hmu : 0 < mu)
    (hl : HasDerivAt (fun e => P (e, t₀)-Q (e, t₀)) lam 0) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 < ε n)
    {G : Set ℝ} (hG : ∀ᵐ s, s ∈ G) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 ((0:ℝ), t₀))
    (he : ∀ n, ∀ᵐ t, (ε n, t) ∈ W → P (ε n, t) ∈ G → Q (ε n, t) ∈ G →
      H (P (ε n, t)) = H (Q (ε n, t))) :
    ∃ V ∈ 𝓝 t₀, ∃ σ, ∀ᵐ t, t ∈ V → H (M t) = σ := by
  let P₁ := fun p => fderiv ℝ P p (0, 1)
  let Q₁ := fun p => fderiv ℝ Q p (0, 1)
  have cP : ContDiffAt ℝ 1 P₁ (0, t₀) :=
    (hP.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have cQ : ContDiffAt ℝ 1 Q₁ (0, t₀) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨K₁, k₁, L₁⟩ := lip_first (hP.of_le (by norm_num))
  obtain ⟨K₂, k₂, L₂⟩ := lip_first (hQ.of_le (by norm_num))
  obtain ⟨K₃, k₃, L₃⟩ := lip_first cP
  obtain ⟨K₄, k₄, L₄⟩ := lip_first cQ
  have t2 : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (0, t₀)) (𝓝 t₀) := continuous_snd.tendsto _
  have tz : Tendsto (fun p : ℝ × ℝ => ((0:ℝ), p.2)) (𝓝 (0, t₀)) (𝓝 (0, t₀)) := by
    have : Continuous fun p : ℝ × ℝ => ((0:ℝ), p.2) := by fun_prop
    exact this.tendsto' _ _ rfl
  have dP : ∀ᶠ t in 𝓝 t₀, HasDerivAt M (P₁ (0, t)) t := by
    have t3 : Tendsto (fun t : ℝ => ((0:ℝ), t)) (𝓝 t₀) (𝓝 (0, t₀)) :=
      (by fun_prop : Continuous fun t : ℝ => ((0:ℝ), t)).tendsto _
    filter_upwards [t3 (hP.eventually (by simp)), hPM.eventually_nhds] with t h2 h3
    exact (slice_deriv h2).congr_of_eventuallyEq (h3.mono fun _ h => h.symm)
  have dQ : ∀ᶠ t in 𝓝 t₀, HasDerivAt M (Q₁ (0, t)) t := by
    have t3 : Tendsto (fun t : ℝ => ((0:ℝ), t)) (𝓝 t₀) (𝓝 (0, t₀)) :=
      (by fun_prop : Continuous fun t : ℝ => ((0:ℝ), t)).tendsto _
    filter_upwards [t3 (hQ.eventually (by simp)), hQM.eventually_nhds] with t h2 h3
    exact (slice_deriv h2).congr_of_eventuallyEq (h3.mono fun _ h => h.symm)
  have pP : ∀ᶠ p in 𝓝 ((0:ℝ), t₀), 0 < P₁ p := by
    refine cP.continuousAt.eventually_const_lt ?_
    rwa [dP.self_of_nhds.unique hM]
  have pQ : ∀ᶠ p in 𝓝 ((0:ℝ), t₀), 0 < Q₁ p := by
    refine cQ.continuousAt.eventually_const_lt ?_
    rwa [dQ.self_of_nhds.unique hM]
  have sep : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0:ℝ), t₀), |P p-Q p-lam*p.1| ≤ lam/2*|p.1| := by
    have h2 := (hP.sub hQ).hasStrictFDerivAt (n := 2) (by norm_num)
    have h3 : fderiv ℝ (fun x => P x-Q x) (0, t₀) (1, 0) = lam := by
      refine HasDerivAt.unique ?_ hl
      have h4 : HasDerivAt (fun e : ℝ => (e, t₀)) ((1:ℝ), (0:ℝ)) 0 :=
        (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) t₀)
      exact HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun e : ℝ => (e, t₀)) h2.hasFDerivAt h4
    have h4 := (tendsto_id.prodMk_nhds tz).eventually (h2.isLittleO.def (half_pos hlam))
    filter_upwards [h4, t2.eventually hPM, t2.eventually hQM] with p h5 h6 h7
    simp only [id] at h5
    have h8 : p-(0, p.2) = p.1 • ((1:ℝ), (0:ℝ)) := by ext <;> simp
    rw [h8, map_smul, h3] at h5
    simp only [h6, h7, sub_self, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h5
    rw [mul_comm lam]
    refine h5.trans_eq ?_
    rw [norm_smul, Prod.norm_def]; simp
  have all := (hP.eventually (by simp)).and <| (hQ.eventually (by simp)).and <| L₁.and <|
    L₂.and <| L₃.and <| L₄.and <| pP.and <| pQ.and <| sep.and <| (t2.eventually dP).and <|
    (t2.eventually dQ).and <| (t2.eventually hPM).and <| (t2.eventually hQM).and <|
    (tz.eventually pP).and hW
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp all
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hε.eventually (gt_mem_nhds hr))
  have near {e t : ℝ} (e0 : 0 ≤ e) (e1 : e < r) (ht : t ∈ Icc (t₀-r/2) (t₀+r/2)) :
      dist (e, t) (0, t₀) < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg e0]
    refine max_lt e1 (abs_lt.mpr ⟨?_, ?_⟩) <;> dsimp only <;> linarith [ht.1, ht.2]
  let δ := fun n => ε (n+N)
  have δ0 (n : ℕ) : 0 < δ n := hε0 _
  have δr (n : ℕ) : δ n < r := hN _ (Nat.le_add_left _ _)
  have nr {t : ℝ} (n : ℕ) (ht : t ∈ Icc (t₀-r/2) (t₀+r/2)) := hall (near (δ0 n).le (δr n) ht)
  have nz {t : ℝ} (ht : t ∈ Icc (t₀-r/2) (t₀+r/2)) := hall (near le_rfl hr ht)
  have hac : t₀-r/2 < t₀+r/2 := by linarith
  set Λ := lam+K₁+K₂+K₃+K₄
  have hΛ : 0 < Λ := by positivity
  have good (R : ℝ × ℝ → ℝ) (h : ∀ n, ∀ t ∈ Icc (t₀-r/2) (t₀+r/2),
      ContDiffAt ℝ 2 R (δ n, t) ∧ 0 < fderiv ℝ R (δ n, t) (0, 1)) (n : ℕ) :
      ∀ᵐ t, t ∈ Icc (t₀-r/2) (t₀+r/2) → R (δ n, t) ∈ G := by
    filter_upwards [null_curve (P := fun t => R (δ n, t))
      (P' := fun t => fderiv ℝ R (δ n, t) (0, 1)) (fun t ht => slice_deriv (h n t ht).1)
      (fun t ht => (h n t ht).2) hG] with t ht hi
    by_contra h2; exact ht hi h2
  obtain ⟨σ, hσ⟩ := split_const hm h1 hac (by positivity : 0 < lam/4) hΛ (M := M)
    (P := fun n t => P (δ n, t)) (Q := fun n t => Q (δ n, t))
    (P' := fun n t => P₁ (δ n, t)) (Q' := fun n t => Q₁ (δ n, t)) (ε := δ)
    (fun N hN => null_curve (fun t ht => (nz ht).2.2.2.2.2.2.2.2.2.1)
      (fun t ht => (nz ht).2.2.2.2.2.2.1) hN)
    (hε.comp (tendsto_add_atTop_nat N)) δ0
    (fun n t ht => slice_deriv (nr n ht).1) (fun n t ht => slice_deriv (nr n ht).2.1)
    (fun n t ht => (nr n ht).2.2.2.2.2.2.1) (fun n t ht => (nr n ht).2.2.2.2.2.2.2.1)
    (fun n t ht => by
      obtain ⟨-, -, -, -, h3, h4, -, -, -, h5, h6, -⟩ := nr n ht
      simp only [abs_of_pos (δ0 n)] at h3 h4
      have h7 : P₁ (0, t) = Q₁ (0, t) := h5.unique h6
      rw [abs_le] at *
      have := δ0 n
      have a1 := mul_nonneg k₁ this.le
      have a2 := mul_nonneg k₂ this.le
      have a3 := mul_nonneg k₃ this.le
      have a4 := mul_nonneg k₄ this.le
      have a5 := mul_pos hlam this
      constructor <;> simp only [Λ] <;> nlinarith [h3.1, h3.2, h4.1, h4.2])
    (fun n t ht => by
      obtain ⟨-, -, -, -, -, -, -, -, h3, -⟩ := nr n ht
      simp only [abs_of_pos (δ0 n)] at h3
      rw [abs_le] at h3
      linarith [h3.1])
    (fun n t ht => by
      obtain ⟨-, -, -, -, -, -, -, -, h3, -⟩ := nr n ht
      simp only [abs_of_pos (δ0 n)] at h3
      rw [abs_le] at h3
      have := δ0 n
      have a1 := mul_nonneg k₁ this.le
      have a2 := mul_nonneg k₂ this.le
      have a3 := mul_nonneg k₃ this.le
      have a4 := mul_nonneg k₄ this.le
      have a5 := mul_pos hlam this
      simp only [Λ]; nlinarith [h3.2])
    (fun n t ht => by
      obtain ⟨-, -, h3, h4, -, -, -, -, -, -, -, h5, h6, -⟩ := nr n ht
      simp only [abs_of_pos (δ0 n)] at h3 h4
      rw [h5] at h3; rw [h6] at h4
      rw [abs_le] at *
      have := δ0 n
      have a1 := mul_nonneg k₁ this.le
      have a2 := mul_nonneg k₂ this.le
      have a3 := mul_nonneg k₃ this.le
      have a4 := mul_nonneg k₄ this.le
      have a5 := mul_pos hlam this
      constructor <;> simp only [Λ] <;> nlinarith [h3.1, h3.2, h4.1, h4.2])
    (fun n => by
      filter_upwards [he (n+N), good P (fun n t ht => ⟨(nr n ht).1, (nr n ht).2.2.2.2.2.2.1⟩) n,
        good Q (fun n t ht => ⟨(nr n ht).2.1, (nr n ht).2.2.2.2.2.2.2.1⟩) n] with t h2 h3 h4 hi
      exact h2 (nr n hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h3 hi) (h4 hi))
  exact ⟨Icc (t₀-r/2) (t₀+r/2), Icc_mem_nhds (by linarith) (by linarith), σ, hσ⟩

/-- Two smooth families that agree at time `0` and separate at positive speed. -/
theorem local_const {H : ℝ → ℝ} (hm : Measurable H) (h1 : ∀ x, H x = 1 ∨ H x = -1)
    {P Q : ℝ × ℝ → ℝ} {M : ℝ → ℝ} {t₀ lam mu : ℝ}
    (hP : ContDiffAt ℝ 2 P (0, t₀)) (hQ : ContDiffAt ℝ 2 Q (0, t₀))
    (hPM : ∀ᶠ t in 𝓝 t₀, P (0, t) = M t) (hQM : ∀ᶠ t in 𝓝 t₀, Q (0, t) = M t)
    (hM : HasDerivAt M mu t₀) (hmu : 0 < mu)
    (hl : HasDerivAt (fun e => P (e, t₀)-Q (e, t₀)) lam 0) (hlam : lam ≠ 0)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 < ε n)
    {G : Set ℝ} (hG : ∀ᵐ s, s ∈ G) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 ((0:ℝ), t₀))
    (he : ∀ n, ∀ᵐ t, (ε n, t) ∈ W → P (ε n, t) ∈ G → Q (ε n, t) ∈ G →
      H (P (ε n, t)) = H (Q (ε n, t))) :
    ∃ V ∈ 𝓝 t₀, ∃ σ, ∀ᵐ t, t ∈ V → H (M t) = σ := by
  rcases hlam.lt_or_gt with h | h
  · refine local_const_pos hm h1 hQ hP hQM hPM hM hmu (lam := -lam) ?_ (by linarith) hε hε0 hG hW
      fun n => (he n).mono fun t ht a b c => (ht a c b).symm
    exact hl.neg.congr_of_eventuallyEq (Eventually.of_forall fun e => by simp)
  · exact local_const_pos hm h1 hP hQ hPM hQM hM hmu hl h hε hε0 hG hW he

/-- Local constancy on an interval gives constancy. -/
theorem glue_const {f : ℝ → ℝ} (h1 : ∀ x, f x = 1 ∨ f x = -1) {I : Set ℝ} (hI : IsPreconnected I)
    (hloc : ∀ x ∈ I, ∃ V ∈ 𝓝 x, ∃ σ, ∀ᵐ t, t ∈ V → f t = σ) :
    ∃ σ, ∀ᵐ t, t ∈ I → f t = σ := by
  let S (σ : ℝ) : Set ℝ := {x | ∀ᶠ y in 𝓝 x, ∃ V ∈ 𝓝 y, ∀ᵐ t, t ∈ V → f t = σ}
  have hS (σ : ℝ) : IsOpen (S σ) := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hloc' : ∀ x ∈ I, x ∈ S 1 ∨ x ∈ S (-1) := by
    intro x hx
    obtain ⟨V, hV, σ, hσ⟩ := hloc x hx
    have h2 : x ∈ S σ := by
      filter_upwards [eventually_mem_nhds_iff.mpr hV] with y hy using ⟨V, hy, hσ⟩
    have h3 : ∃ t, t ∈ V ∧ f t = σ := by
      by_contra h
      push Not at h
      have h4 : volume V = 0 := by
        rw [ae_iff] at hσ
        exact measure_mono_null (fun t ht (h5 : t ∈ V → f t = σ) => h t ht (h5 ht)) hσ
      exact (Measure.measure_pos_of_mem_nhds volume hV).ne' h4
    obtain ⟨t, -, ht⟩ := h3
    rcases h1 t with h | h
    · left; rwa [← h, ht]
    · right; rwa [← h, ht]
  have fin (σ : ℝ) (h : ∀ x ∈ I, x ∈ S σ) : ∀ᵐ t, t ∈ I → f t = σ := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x hx => ?_
    rw [mem_ofPred_eq, Classical.not_imp] at hx
    obtain ⟨V, hV, h2⟩ := (h x hx.1).self_of_nhds
    rw [ae_iff] at h2
    refine ⟨_, inter_mem_nhdsWithin _ hV, ?_⟩
    refine measure_mono_null ?_ h2
    intro t ht h3
    have := ht.1
    rw [mem_ofPred_eq, Classical.not_imp] at this
    exact this.2 (h3 ht.2)
  by_cases a : ∃ x ∈ I, x ∈ S 1
  · by_cases b : ∃ x ∈ I, x ∈ S (-1)
    · exfalso
      obtain ⟨x, hx, hx1⟩ := a
      obtain ⟨y, hy, hy1⟩ := b
      obtain ⟨z, -, z1, z2⟩ := hI (S 1) (S (-1)) (hS _) (hS _) hloc' ⟨x, hx, hx1⟩ ⟨y, hy, hy1⟩
      obtain ⟨V, hV, v1⟩ := z1.self_of_nhds
      obtain ⟨V', hV', v2⟩ := z2.self_of_nhds
      rw [ae_iff] at v1 v2
      have h4 : volume (V ∩ V') = 0 := by
        refine measure_mono_null (fun t ht => ?_) (measure_union_null v1 v2)
        by_contra h
        rw [mem_union, not_or] at h
        have e1 := (not_not.mp h.1 : t ∈ V → f t = 1) ht.1
        have e2 := (not_not.mp h.2 : t ∈ V' → f t = -1) ht.2
        rw [e1] at e2; norm_num at e2
      exact (Measure.measure_pos_of_mem_nhds volume (inter_mem hV hV')).ne' h4
    · push Not at b
      exact ⟨1, fin 1 fun x hx => (hloc' x hx).resolve_right (b x hx)⟩
  · push Not at a
    exact ⟨-1, fin (-1) fun x hx => (hloc' x hx).resolve_left (a x hx)⟩

end SphereFive
