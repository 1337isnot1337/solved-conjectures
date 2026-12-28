import Conjectures.DiscAlgebraHomeomorphisms.Sweep
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Complex.OpenMapping

/-!
# An arc that is mapped to a point

Suppose that the homeomorphism `e` of the open disc extends continuously by `H` to the closed disc
and that `H` is constant on an arc.  Then the boundary values of `f ∘ e` are constant on this arc.
This replaces the use of Lindelöf's theorem on asymptotic values; the proof applies the maximum
principle to the image of a sector.
-/

open Set Filter Topology Metric
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp (((t : ℝ) : ℂ) * Complex.I)

theorem tendsto_radial (θ : ℝ) :
    Tendsto (fun x : ℝ => Complex.exp (x + θ * Complex.I)) (𝓝[<] 0) (𝓝[ball 0 1] (𝐞 θ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun x : ℝ => Complex.exp (x + θ * Complex.I)) (𝓝 0)
        (𝓝 (Complex.exp ((0 : ℝ) + θ * Complex.I))) := Continuous.tendsto (by fun_prop) 0
    rw [Complex.ofReal_zero, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hx

/-- The maximum principle on the image of a sector.  If the bounded function `u` tends to `0` along
two radii, and `H` maps the arc between them to a point, then `u ∘ e` has boundary value `0` between
the two radii. -/
theorem boundary_zero_between {e : OpenPartialHomeomorph ℂ ℂ} (hs : e.source = ball 0 1)
    (ht : e.target = ball 0 1) {u U H : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hU : ContinuousOn U (closedBall 0 1)) (hUu : ∀ z ∈ ball (0 : ℂ) 1, U z = u (e z))
    (hH : ContinuousOn H (closedBall 0 1)) (hHe : ∀ z ∈ ball (0 : ℂ) 1, H z = e z) {η : ℂ}
    (hη : ‖η‖ = 1) {θ₁ θ₂ : ℝ} (hHη : ∀ θ ∈ Icc θ₁ θ₂, H (𝐞 θ) = η) (h1 : U (𝐞 θ₁) = 0)
    (h2 : U (𝐞 θ₂) = 0) {θ : ℝ} (hθ : θ ∈ Ioo θ₁ θ₂) : U (𝐞 θ) = 0 := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hU
  set M := max M₀ 1 with hMdef
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖U z‖ ≤ M := fun z hz => (hM₀ z hz).trans (le_max_left _ _)
  have hM1 : 1 ≤ M := le_max_right _ _
  have hsymm : ∀ v ∈ ball (0 : ℂ) 1, e.symm v ∈ ball (0 : ℂ) 1 ∧ e (e.symm v) = v := fun v hv => by
    rw [← ht] at hv
    exact ⟨by rw [← hs]; exact e.map_target hv, e.right_inv hv⟩
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, e z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [← ht]; exact e.map_source (by rw [hs]; exact hz)
  have huM : ∀ v ∈ ball (0 : ℂ) 1, ‖u v‖ ≤ M := fun v hv => by
    obtain ⟨h3, h4⟩ := hsymm v hv
    have := hM _ (ball_subset_closedBall h3)
    rwa [hUu _ h3, h4] at this
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hexp : ∀ w : ℂ, w.re ≤ 0 → Complex.exp w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hw
  have hexp' : ∀ w : ℂ, w.re < 0 → Complex.exp w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hw
  -- the inner radius of the sector
  have hside : ∀ θ', U (𝐞 θ') = 0 → ∀ᶠ x : ℝ in 𝓝[<] 0, ‖U (Complex.exp (x + θ' * Complex.I))‖ < ε := by
    intro θ' h
    have hm : (𝐞 θ') ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_e θ').le
    have h3 := ((hU _ hm).mono ball_subset_closedBall).tendsto.comp (tendsto_radial θ')
    have h4 := h3.norm
    rw [h, norm_zero] at h4
    exact h4.eventually_lt_const hε
  obtain ⟨x₁, hx₁, hx₁S⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 ((hside θ₁ h1).and (hside θ₂ h2))
  set x₀ : ℝ := x₁ / 2 with hx₀
  have hx₁0 : x₁ < 0 := hx₁
  have hx₀0 : x₀ < 0 := by rw [hx₀]; linarith
  have hsides : ∀ x ∈ Ico x₀ 0, ‖U (Complex.exp (x + θ₁ * Complex.I))‖ ≤ ε ∧
      ‖U (Complex.exp (x + θ₂ * Complex.I))‖ ≤ ε := fun x hx => by
    have := hx₁S (show x ∈ Ioo x₁ 0 from ⟨by linarith [hx.1], hx.2⟩)
    exact ⟨this.1.le, this.2.le⟩
  -- the rectangle
  let R : Set ℂ := Ioo x₀ 0 ×ℂ Ioo θ₁ θ₂
  let R' : Set ℂ := Icc x₀ 0 ×ℂ Icc θ₁ θ₂
  have hRo : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hR'c : IsCompact R' := isCompact_Icc.reProdIm isCompact_Icc
  have hRR' : R ⊆ R' := fun w hw =>
    ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hRb : Complex.exp '' R ⊆ ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hexp' w hw.1.2
  have hexpo : IsOpen (Complex.exp '' R) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h3 : map Complex.exp (𝓝 w) = 𝓝 (Complex.exp w) :=
      (Complex.hasStrictDerivAt_exp w).map_nhds_eq (Complex.exp_ne_zero w)
    rw [← h3]; exact image_mem_map (hRo.mem_nhds hw)
  set V : Set ℂ := e '' (Complex.exp '' R) with hV
  have hVo : IsOpen V := e.isOpen_image_of_subset_source hexpo (by rw [hs]; exact hRb)
  have hVb : V ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact hmap z (hRb hz)
  -- the closure of `V`
  have hclV : closure V ⊆ (fun w => H (Complex.exp w)) '' R' := by
    have hc : IsCompact ((fun w => H (Complex.exp w)) '' R') :=
      hR'c.image_of_continuousOn (hH.comp (by fun_prop) fun w hw => hexp w hw.1.2)
    refine closure_minimal ?_ hc.isClosed
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hRR' hw, hHe _ (hexp' w hw.1.2)⟩
  -- the inner arc has an image in a smaller disc
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ < 1, ∀ y ∈ Icc θ₁ θ₂, ‖e (Complex.exp (x₀ + y * Complex.I))‖ ≤ ρ := by
    have hsub : (fun y : ℝ => Complex.exp (x₀ + y * Complex.I)) '' Icc θ₁ θ₂ ⊆ ball 0 1 := by
      rintro _ ⟨y, -, rfl⟩; exact hexp' _ (by simpa using hx₀0)
    have hc : IsCompact (e '' ((fun y : ℝ => Complex.exp (x₀ + y * Complex.I)) '' Icc θ₁ θ₂)) :=
      (isCompact_Icc.image (by fun_prop)).image_of_continuousOn
        (e.continuousOn.mono (by rw [hs]; exact hsub))
    obtain ⟨ρ, hρ, h⟩ := exists_lt_subset_ball hc.isClosed (r := 1) (x := 0) (by
      rintro _ ⟨z, hz, rfl⟩; exact hmap z (hsub hz))
    exact ⟨ρ, hρ, fun y hy => (mem_ball_zero_iff.1 (h ⟨_, ⟨y, hy, rfl⟩, rfl⟩)).le⟩
  -- the auxiliary function
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M * Real.exp (-(K * (1 - ρ))) ≤ ε := by
    have hr : Real.exp (-(1 - ρ)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / M by positivity) hr
    refine ⟨K, ?_⟩
    rw [← Real.exp_nat_mul] at hK
    rw [show -((K : ℝ) * (1 - ρ)) = K * -(1 - ρ) by ring]
    have := mul_le_mul_of_nonneg_left hK.le (show 0 ≤ M by linarith)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  let B : ℂ → ℂ := fun v => Complex.exp (-(K * (1 - (starRingEnd ℂ) η * v)))
  have hBc : Continuous B := by fun_prop
  have hBn : ∀ v, ‖B v‖ = Real.exp (-(K * (1 - ((starRingEnd ℂ) η * v).re))) := fun v => by
    simp only [B, Complex.norm_exp]; congr 1; simp
  have hre : ∀ v, ((starRingEnd ℂ) η * v).re ≤ ‖v‖ := fun v =>
    (Complex.re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj, hη, one_mul])
  have hB1 : ∀ v, ‖v‖ ≤ 1 → ‖B v‖ ≤ 1 := fun v hv => by
    rw [hBn, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [hre v])
  have hBη : B η = 1 := by
    have : (starRingEnd ℂ) η * η = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
    simp only [B, this]; simp
  have hηb : η ∉ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hη]; exact lt_irrefl _
  -- points of the closure
  have hclass : ∀ v ∈ closure V, v = η ∨ v ∈ ball (0 : ℂ) 1 ∧ (v ∉ V → ‖u v * B v‖ ≤ ε) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hclV hv
    have hw1 : w.re ∈ Icc x₀ 0 := hw.1
    have hw2 : w.im ∈ Icc θ₁ θ₂ := hw.2
    have hwe : (w.re : ℂ) + w.im * Complex.I = w := Complex.re_add_im w
    rcases hw1.2.eq_or_lt with h0 | h0
    · left
      have : w = w.im * Complex.I := by rw [← hwe, h0]; simp
      change H (Complex.exp w) = η
      rw [this]; exact hHη _ hw2
    · right
      have hb := hexp' w h0
      have hHw : H (Complex.exp w) = e (Complex.exp w) := hHe _ hb
      simp only [hHw]
      refine ⟨hmap _ hb, fun hnV => ?_⟩
      have hub : ‖u (e (Complex.exp w))‖ ≤ M := huM _ (hmap _ hb)
      have hBb := hB1 _ (mem_ball_zero_iff.1 (hmap _ hb)).le
      have hcase : w.re = x₀ ∨ w.im = θ₁ ∨ w.im = θ₂ := by
        by_contra hcon
        push Not at hcon
        exact hnV ⟨_, ⟨w, ⟨⟨lt_of_le_of_ne hw1.1 hcon.1.symm, h0⟩,
          ⟨lt_of_le_of_ne hw2.1 hcon.2.1.symm, lt_of_le_of_ne hw2.2 hcon.2.2⟩⟩, rfl⟩, rfl⟩
      rw [norm_mul]
      rcases hcase with h | h | h
      · have h3 : ‖e (Complex.exp w)‖ ≤ ρ := by
          have := hρ _ hw2; rwa [← h, hwe] at this
        have h4 : ‖B (e (Complex.exp w))‖ ≤ Real.exp (-(K * (1 - ρ))) := by
          rw [hBn, Real.exp_le_exp, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (by linarith [hre (e (Complex.exp w))])
            (Nat.cast_nonneg _)
        exact (mul_le_mul hub h4 (norm_nonneg _) (by linarith)).trans hK
      · have h3 := (hsides w.re ⟨hw1.1, h0⟩).1
        rw [← h, hwe, hUu _ hb] at h3
        exact (mul_le_mul h3 hBb (norm_nonneg _) hε.le).trans (mul_one _).le
      · have h3 := (hsides w.re ⟨hw1.1, h0⟩).2
        rw [← h, hwe, hUu _ hb] at h3
        exact (mul_le_mul h3 hBb (norm_nonneg _) hε.le).trans (mul_one _).le
  have huBM : ∀ v ∈ ball (0 : ℂ) 1, ‖u v * B v‖ ≤ M := fun v hv => by
    rw [norm_mul]
    exact (mul_le_mul (huM v hv) (hB1 v (mem_ball_zero_iff.1 hv).le) (norm_nonneg _)
      (by linarith)).trans (mul_one _).le
  have huBd : DifferentiableOn ℂ (fun v => u v * B v) (ball 0 1) := hu.mul (by fun_prop)
  -- the maximum principle, for all powers
  have hmax : ∀ v ∈ V, ∀ m : ℕ, ‖u v * B v‖ ^ m * ‖v - η‖ ≤ ε ^ m * 2 := by
    intro v hv m
    let Φ : ℂ → ℂ := fun v => (u v * B v) ^ m * (v - η)
    have hΦd : DifferentiableOn ℂ Φ (ball 0 1) := (huBd.pow m).mul (by fun_prop)
    have hΦ : DiffContOnCl ℂ Φ V := by
      refine ⟨hΦd.mono hVb, fun v hv => ?_⟩
      rcases hclass v hv with rfl | ⟨hvb, -⟩
      · have hΦv : Φ v = 0 := by simp [Φ]
        rw [ContinuousWithinAt, hΦv]
        refine squeeze_zero_norm' (a := fun x => M ^ m * ‖x - v‖) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rcases hclass x hx with rfl | ⟨hxb, -⟩
          · simp [Φ]
          · simp only [Φ, norm_mul (_ ^ m), norm_pow]
            gcongr
            exact huBM x hxb
        · have : Tendsto (fun x => M ^ m * ‖x - v‖) (𝓝 v) (𝓝 (M ^ m * ‖v - v‖)) :=
            Continuous.tendsto (by fun_prop) v
          rw [sub_self, norm_zero, mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
      · exact (hΦd.continuousOn.continuousAt (isOpen_ball.mem_nhds hvb)).continuousWithinAt
    have hfr : ∀ v ∈ frontier V, ‖Φ v‖ ≤ ε ^ m * 2 := by
      intro v hv
      rw [hVo.frontier_eq] at hv
      rcases hclass v hv.1 with rfl | ⟨hvb, h⟩
      · simp only [Φ, sub_self, mul_zero, norm_zero]; positivity
      · simp only [Φ, norm_mul (_ ^ m), norm_pow]
        have h3 := h hv.2
        have h4 : ‖v - η‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [hη]; linarith [mem_ball_zero_iff.1 hvb])
        gcongr
    have := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset hVb) hΦ hfr
      (subset_closure hv)
    simpa only [Φ, norm_mul (_ ^ m), norm_pow] using this
  have hVε : ∀ v ∈ V, ‖u v * B v‖ ≤ ε := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have hvη : 0 < ‖v - η‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hηb (h ▸ hVb hv))
    have hq : 1 < ‖u v * B v‖ / ε := (one_lt_div hε).2 hcon
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / ‖v - η‖) hq
    have h3 := hmax v hv m
    rw [div_lt_iff₀ hvη, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hm
    linarith
  -- pass to the boundary along the radius of angle `θ`
  have hm : (𝐞 θ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_e θ).le
  have hθ' : θ ∈ Icc θ₁ θ₂ := Ioo_subset_Icc_self hθ
  have hUl := ((hU _ hm).mono ball_subset_closedBall).tendsto.comp (tendsto_radial θ)
  have hHl := ((hH _ hm).mono ball_subset_closedBall).tendsto.comp (tendsto_radial θ)
  rw [hHη θ hθ'] at hHl
  have hBl := (hBc.tendsto η).comp hHl
  rw [hBη] at hBl
  have hl := (hUl.mul hBl).norm
  rw [mul_one] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT hx₀0] with x hx
  have hxb := hexp' (x + θ * Complex.I) (by simpa using hx.2)
  have := hVε (e (Complex.exp (x + θ * Complex.I)))
    ⟨_, ⟨_, ⟨by simpa using hx, by simpa using hθ⟩, rfl⟩, rfl⟩
  simpa only [Function.comp, hUu _ hxb, hHe _ hxb] using this

/-- If `H` maps an arc to a point, then the boundary values are constant on this arc. -/
theorem const_on_arc {e : OpenPartialHomeomorph ℂ ℂ} (hs : e.source = ball 0 1)
    (ht : e.target = ball 0 1) {f F H : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hF : ContinuousOn F (closedBall 0 1)) (hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = f (e z))
    (hH : ContinuousOn H (closedBall 0 1)) (hHe : ∀ z ∈ ball (0 : ℂ) 1, H z = e z) {η : ℂ}
    (hη : ‖η‖ = 1) {p q : ℝ} (hHη : ∀ θ ∈ Ioo p q, H (𝐞 θ) = η) :
    ∀ θ₁ ∈ Ioo p q, ∀ θ₂ ∈ Ioo p q, θ₁ < θ₂ → F (𝐞 θ₁) = F (𝐞 θ₂) := by
  intro θ₁ h1 θ₂ h2 h12
  by_contra hne
  have hsub : Icc θ₁ θ₂ ⊆ Ioo p q := fun θ hθ => ⟨h1.1.trans_le hθ.1, hθ.2.trans_lt h2.2⟩
  have hcirc : ContinuousOn (fun θ : ℝ => F (𝐞 θ)) (Icc θ₁ θ₂) :=
    hF.comp (by fun_prop) fun θ _ => mem_closedBall_zero_iff.2 (norm_e θ).le
  have hval : ∀ θ ∈ Icc θ₁ θ₂, F (𝐞 θ) = F (𝐞 θ₁) ∨ F (𝐞 θ) = F (𝐞 θ₂) := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with rfl | h3
    · exact Or.inl rfl
    rcases hθ.2.eq_or_lt with rfl | h4
    · exact Or.inr rfl
    have := boundary_zero_between (u := fun v => (f v - F (𝐞 θ₁)) * (f v - F (𝐞 θ₂)))
      (U := fun z => (F z - F (𝐞 θ₁)) * (F z - F (𝐞 θ₂))) hs ht
      ((hf.sub_const _).mul (hf.sub_const _))
      ((hF.sub continuousOn_const).mul (hF.sub continuousOn_const))
      (fun z hz => by simp only [hFf z hz]) hH hHe hη (fun θ hθ => hHη θ (hsub hθ))
      (by simp) (by simp) ⟨h3, h4⟩
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hpre : IsPreconnected ((fun θ : ℝ => F (𝐞 θ)) '' Icc θ₁ θ₂) :=
    isPreconnected_Icc.image _ hcirc
  have hinf := hpre.infinite_of_nontrivial
    ⟨_, ⟨θ₁, left_mem_Icc.2 h12.le, rfl⟩, _, ⟨θ₂, right_mem_Icc.2 h12.le, rfl⟩, hne⟩
  refine hinf ((Set.toFinite {F (𝐞 θ₁), F (𝐞 θ₂)}).subset ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact hval θ hθ

end DiscAlgebraHomeomorphisms
