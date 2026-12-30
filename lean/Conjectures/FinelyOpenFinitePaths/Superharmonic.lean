import Conjectures.FinelyOpenFinitePaths.Kernel

/-!
# Superharmonic functions, polar sets and the fine topology

Elementary facts: local integrability, sums, restriction to open sets, polar sets have measure
zero, the fundamental solution is superharmonic, and the fine topology refines the usual one.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ}

section entire
variable {u v : Eu n → EReal}

lemma SuperharmonicOn.exists_point (hu : SuperharmonicOn u univ) : ∃ z, u z ≠ ⊤ :=
  (hu.exists_ne_top 0 (mem_univ _)).imp fun _ h => h.2

lemma SuperharmonicOn.integrableOn (hu : SuperharmonicOn u univ) {K : Set (Eu n)}
    (hK : Bornology.IsBounded K) : IntegrableOn (fun y => (u y).toReal) K := by
  obtain ⟨z, hz⟩ := hu.exists_point
  obtain ⟨r, hr⟩ := hK.subset_closedBall z
  exact (hu.mean_le z (max r 1) (by positivity) (subset_univ _) hz).2.1.mono_set
    (hr.trans (closedBall_subset_closedBall (le_max_left _ _)))

lemma SuperharmonicOn.ae_ne_top (hu : SuperharmonicOn u univ) : ∀ᵐ y, u y ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hu.exists_point
  have h : ∀ k : ℕ, ∀ᵐ y, y ∈ closedBall z ((k : ℝ) + 1) → u y ≠ ⊤ := fun k =>
    (ae_restrict_iff' measurableSet_closedBall).1
      (hu.mean_le z ((k : ℝ) + 1) (by positivity) (subset_univ _) hz).1
  filter_upwards [ae_all_iff.2 h] with y hy
  obtain ⟨k, hk⟩ := exists_nat_ge (dist y z)
  exact hy k (mem_closedBall.2 (by linarith))

lemma SuperharmonicOn.mono_univ (hu : SuperharmonicOn u univ) {Ω : Set (Eu n)} (hΩ : IsOpen Ω) :
    SuperharmonicOn u Ω where
  lsc := hu.lsc.mono (subset_univ _)
  ne_bot z _ := hu.ne_bot z (mem_univ z)
  exists_ne_top z hz := by
    have h1 : IsOpen (connectedComponentIn Ω z) := hΩ.connectedComponentIn
    have h2 : 0 < volume (connectedComponentIn Ω z) :=
      h1.measure_pos _ ⟨z, mem_connectedComponentIn hz⟩
    by_contra! h
    exact h2.ne' (measure_mono_null (fun y hy => not_not.2 (h y hy)) (ae_iff.1 hu.ae_ne_top))
  mean_le z r hr _ hz := hu.mean_le z r hr (subset_univ _) hz

lemma SuperharmonicOn.add (hu : SuperharmonicOn u univ) (hv : SuperharmonicOn v univ) :
    SuperharmonicOn (fun y => u y + v y) univ where
  lsc := hu.lsc.add' hv.lsc fun y _ => EReal.continuousAt_add
    (Or.inr (hv.ne_bot y (mem_univ _))) (Or.inl (hu.ne_bot y (mem_univ _)))
  ne_bot z hz := EReal.add_ne_bot_iff.2 ⟨hu.ne_bot z hz, hv.ne_bot z hz⟩
  exists_ne_top z hz := by
    have h : ∀ᵐ y, u y ≠ ⊤ ∧ v y ≠ ⊤ := hu.ae_ne_top.and hv.ae_ne_top
    obtain ⟨y, h1, h2⟩ := h.exists
    refine ⟨y, by simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ],
      EReal.add_ne_top h1 h2⟩
  mean_le z r hr h hz := by
    have hub := fun y => hu.ne_bot y (mem_univ _)
    have hvb := fun y => hv.ne_bot y (mem_univ _)
    have h1 : u z ≠ ⊤ := fun h => hz (by simp only [h]; exact EReal.top_add_of_ne_bot (hvb z))
    have h2 : v z ≠ ⊤ := fun h => hz (by simp only [h]; exact EReal.add_top_of_ne_bot (hub z))
    obtain ⟨a1, a2, a3⟩ := hu.mean_le z r hr h h1
    obtain ⟨b1, b2, b3⟩ := hv.mean_le z r hr h h2
    have e : (fun y => (u y + v y).toReal) =ᵐ[volume.restrict (closedBall z r)]
        fun y => (u y).toReal + (v y).toReal := by
      filter_upwards [a1, b1] with y h1 h2 using EReal.toReal_add h1 (hub y) h2 (hvb y)
    refine ⟨?_, (a2.add b2).congr e.symm, ?_⟩
    · filter_upwards [a1, b1] with y h1 h2 using EReal.add_ne_top h1 h2
    · rw [average_congr e, EReal.toReal_add h1 (hub z) h2 (hvb z)]
      rw [setAverage_eq] at a3 b3 ⊢
      rw [integral_add a2 b2, smul_add]
      exact add_le_add a3 b3

lemma IsPolar.union {Z Z' : Set (Eu n)} (h : IsPolar Z) (h' : IsPolar Z') : IsPolar (Z ∪ Z') := by
  obtain ⟨u, hu, hZ⟩ := h
  obtain ⟨v, hv, hZ'⟩ := h'
  refine ⟨_, hu.add hv, ?_⟩
  rintro z (hz | hz)
  · simp only [hZ z hz]; exact EReal.top_add_of_ne_bot (hv.ne_bot z (mem_univ _))
  · simp only [hZ' z hz]; exact EReal.add_top_of_ne_bot (hu.ne_bot z (mem_univ _))

lemma IsPolar.mono {Z Z' : Set (Eu n)} (h : IsPolar Z) (h' : Z' ⊆ Z) : IsPolar Z' := by
  obtain ⟨u, hu, hZ⟩ := h
  exact ⟨u, hu, fun z hz => hZ z (h' hz)⟩

lemma IsPolar.measure_zero {Z : Set (Eu n)} (h : IsPolar Z) : volume Z = 0 := by
  obtain ⟨u, hu, hZ⟩ := h
  exact measure_mono_null (fun y hy => not_not.2 (hZ y hy)) (ae_iff.1 hu.ae_ne_top)

end entire

/-! ### The fundamental solution is superharmonic -/

lemma tendsto_profile (hn : 2 ≤ n) : Tendsto (profile n) (𝓝[>] 0) atTop := by
  by_cases h : n = 2
  · have h1 : (profile n) = fun q => -(Real.log q) / 2 := by ext q; simp [profile, h]
    rw [h1]
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const two_pos
  · have h1 : (profile n) = fun q => q ^ (-(((n : ℝ) - 2) / 2)) := by
      ext q; simp only [profile, h, ↓reduceIte]; congr 1; ring
    rw [h1]
    have : (2 : ℝ) < n := by exact_mod_cast lt_of_le_of_ne hn (Ne.symm h)
    exact tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- The fundamental solution with pole `x` as a function with the value `∞` at the pole. -/
noncomputable def pole (x y : Eu n) : EReal :=
  open Classical in if y = x then ⊤ else (fundamental (y - x) : ℝ)

lemma fundEps_le_pole (hn : 2 ≤ n) (x y : Eu n) (ε : ℝ) : (fundEps ε x y : EReal) ≤ pole x y := by
  unfold pole
  split_ifs with h
  · exact le_top
  · exact_mod_cast fundEps_le hn h ε

lemma exists_fundEps_gt (hn : 2 ≤ n) (x : Eu n) (C : ℝ) : ∃ ε, 0 < ε ∧ C < fundEps ε x x := by
  have h := ((tendsto_profile hn).eventually_gt_atTop C).and self_mem_nhdsWithin
  obtain ⟨q, hq, hq0⟩ := h.exists
  refine ⟨√q, Real.sqrt_pos.2 hq0, ?_⟩
  simpa [fundEps, Real.sq_sqrt (le_of_lt hq0)] using hq

lemma continuousAt_fundamental {x y : Eu n} (h : y ≠ x) :
    ContinuousAt (fun y => fundamental (y - x)) y := by
  have hp : 0 < ‖y - x‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity
  exact (hasDerivAt_profile hp).continuousAt.comp (f := fun y => ‖y - x‖ ^ 2) (by fun_prop)

lemma superharmonic_pole (hn : 2 ≤ n) (x : Eu n) : SuperharmonicOn (pole x) univ := by
  have hne := ae_ne (by omega : 1 ≤ n) x volume Measure.AbsolutelyContinuous.rfl
  have hval : ∀ y, y ≠ x → pole x y = (fundamental (y - x) : ℝ) := fun y h => by simp [pole, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine lowerSemicontinuousOn_univ_iff.2 fun y c hc => ?_
    by_cases h : y = x
    · subst h
      have hc' : c < ⊤ := by simpa [pole] using hc
      obtain ⟨C, hC⟩ := EReal.lt_iff_exists_real_btwn.1 hc'
      obtain ⟨ε, hε, hCε⟩ := exists_fundEps_gt hn y C
      filter_upwards [(contDiff_fundEps hε y 0).continuous.continuousAt.eventually_const_lt hCε]
        with w hw
      exact hC.1.trans ((EReal.coe_lt_coe_iff.2 hw).trans_le (fundEps_le_pole hn y w ε))
    · replace hc : c < pole x y := hc
      rw [hval y h] at hc
      have h1 := (continuous_coe_real_ereal.tendsto _).comp (continuousAt_fundamental h)
      filter_upwards [h1.eventually_const_lt hc, isOpen_ne.mem_nhds h] with w hw hw'
      change c < pole x w
      rw [hval w hw']; exact hw
  · intro y _
    by_cases h : y = x
    · simp [pole, h]
    · rw [hval y h]; exact EReal.coe_ne_bot _
  · intro z hz
    obtain ⟨y, hy⟩ := hne.exists
    exact ⟨y, by simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ],
      by rw [hval y hy]; exact EReal.coe_ne_top _⟩
  · intro z r hr _ hz
    have hzx : z ≠ x := by rintro rfl; exact hz (by simp [pole])
    obtain ⟨h1, h2⟩ := fundamental_mean hn hzx hr
    have e : (fun y => (pole x y).toReal) =ᵐ[volume.restrict (closedBall z r)]
        fun y => fundamental (y - x) := by
      filter_upwards [ae_restrict_of_ae hne] with y hy
      rw [hval y hy, EReal.toReal_coe]
    refine ⟨?_, h1.congr e.symm, ?_⟩
    · filter_upwards [ae_restrict_of_ae hne] with y hy
      rw [hval y hy]; exact EReal.coe_ne_top _
    · rw [average_congr e, hval z hzx, EReal.toReal_coe]; exact h2

/-! ### The fine topology -/

lemma finelyOpen_preimage {u : Eu n → EReal} (hu : SuperharmonicOn u univ) {O : Set EReal}
    (hO : IsOpen O) : FinelyOpen (u ⁻¹' O) := by
  have h : fineTopology n ≤ TopologicalSpace.induced u inferInstance := iInf₂_le u hu
  exact h _ (isOpen_induced hO)

lemma finelyOpen_ball (hn : 2 ≤ n) (c : Eu n) (r : ℝ) : FinelyOpen (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]; exact @isOpen_empty _ (fineTopology n)
  have hs := superharmonicOn_coe (by omega : 1 ≤ n) isOpen_univ
    (fun y _ => (contDiff_fundEps one_pos c 2).contDiffAt)
    (fun y _ => lap_fundEps_nonpos hn one_pos c y)
  have : ball c r = (fun y => ((fundEps 1 c y : ℝ) : EReal)) ⁻¹' Ioi ((profile n (r ^ 2 + 1) : ℝ) :
      EReal) := by
    ext y
    rw [mem_ball, dist_eq_norm, mem_preimage, mem_Ioi, EReal.coe_lt_coe_iff, fundEps, one_pow]
    constructor
    · intro h
      exact profile_strictAnti hn (by positivity) (by nlinarith [norm_nonneg (y - c)])
    · intro h
      by_contra! h'
      exact absurd h (not_lt.2 (profile_antitone hn (by positivity) (by nlinarith)))
  rw [this]
  exact finelyOpen_preimage hs isOpen_Ioi

lemma FinelyOpen.inter {V V' : Set (Eu n)} (h : FinelyOpen V) (h' : FinelyOpen V') :
    FinelyOpen (V ∩ V') :=
  @IsOpen.inter _ (fineTopology n) _ _ h h'

lemma base_mono {A A' : Set (Eu n)} (h : A ⊆ A') : base A ⊆ base A' := fun _ hy =>
  (@closure_mono _ (fineTopology n) _ _ (sdiff_subset_sdiff_left h)) hy

/-- A finely closed set contains its base. -/
lemma base_subset_compl {V : Set (Eu n)} (h : FinelyOpen V) : base Vᶜ ⊆ Vᶜ := fun _ hy =>
  (@closure_minimal _ (fineTopology n) _ _ sdiff_subset
    ((@isClosed_compl_iff _ (fineTopology n) _).2 h)) hy

end FinelyOpenFinitePaths
