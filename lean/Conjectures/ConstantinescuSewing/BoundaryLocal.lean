import Conjectures.ConstantinescuSewing.Reflection

/-!
# Conformal maps at a regular boundary point

`CutDomain D σ Q` says that `D` is a simply connected domain in the right half-plane whose boundary
in the sphere is the closed curve `σ : ℝ → ℂ` together with `∞`, and that the boundary is an
analytic arc with `D` on its left-hand side at each parameter outside the countable set `Q`.
-/

open Set Filter Topology Metric Complex

namespace ConstantinescuSewing

/-- `D` has the analytic boundary arc `σ` near `σ τ`, and `D` is on the left of the arc. -/
def RegularAt (D : Set ℂ) (σ : ℝ → ℂ) (τ : ℝ) : Prop :=
  ∃ r > 0, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball (τ : ℂ) r) ∧ InjOn χ (ball (τ : ℂ) r) ∧
    (∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) r → χ x = σ x) ∧
    (∀ z ∈ ball (τ : ℂ) r, 0 < z.im → χ z ∈ D) ∧ (∀ z ∈ ball (τ : ℂ) r, z.im < 0 → χ z ∉ D)

/-- A simply connected domain in the right half-plane, bounded by the curve `σ` and `∞`. -/
structure CutDomain (D : Set ℂ) (σ : ℝ → ℂ) (Q : Set ℝ) : Prop where
  isOpen : IsOpen D
  simply : IsSimplyConnected D
  re_pos : ∀ z ∈ D, 0 < z.re
  cont : Continuous σ
  inj : Function.Injective σ
  tendsto : Tendsto σ (cocompact ℝ) (cocompact ℂ)
  closure_subset : closure D ⊆ D ∪ range σ
  notMem : ∀ τ, σ τ ∉ D
  countable : Q.Countable
  regular : ∀ τ, τ ∉ Q → RegularAt D σ τ

/-- A pair of inverse conformal maps between `D` and the unit disc. -/
structure DiscMap (D : Set ℂ) (f g : ℂ → ℂ) : Prop where
  df : DifferentiableOn ℂ f D
  dg : DifferentiableOn ℂ g (ball 0 1)
  mf : MapsTo f D (ball 0 1)
  mg : MapsTo g (ball 0 1) D
  gf : ∀ z ∈ D, g (f z) = z
  fg : ∀ w ∈ ball (0 : ℂ) 1, f (g w) = w

variable {D : Set ℂ} {σ : ℝ → ℂ} {Q : Set ℝ} {f g : ℂ → ℂ}

theorem CutDomain.exists_discMap (h : CutDomain D σ Q) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    ∃ f g, DiscMap D f g ∧ f z₀ = 0 := by
  have hne : ∀ z ∈ D, z + 1 ≠ 0 := by
    intro z hz h0
    have := congrArg re h0
    have h2 := h.re_pos z hz
    simp at this; linarith
  obtain ⟨f, g, h1, h2, h3, h4, h5, h6, h7⟩ := exists_riemann_map h.isOpen h.simply
    (e := fun z => (z - 1) / (z + 1)) (DifferentiableOn.fun_div (by fun_prop) (by fun_prop) hne)
    (by
      intro z hz w hw hzw
      have := (div_eq_div_iff (hne z hz) (hne w hw)).1 hzw
      have h3 : 2 * (z - w) = 0 := by linear_combination this
      simpa [sub_eq_zero] using h3)
    (by
      intro z hz
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]
      nlinarith [h.re_pos z hz]) hz₀
  exact ⟨f, g, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩

/-- The modulus of the map tends to one at the boundary. -/
lemma DiscMap.norm_tendsto (m : DiscMap D f g) {p : ℂ} (hp : p ∉ D) :
    Tendsto (fun z => ‖f z‖) (𝓝[D] p) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := g '' closedBall 0 (1 - ε)
  have hs : closedBall (0 : ℂ) (1 - ε) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (m.dg.continuousOn.mono hs)
  have hpK : p ∉ K := by
    rintro ⟨y, hy, rfl⟩; exact hp (m.mg (hs hy))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK)] with z hz hz2
  have h1 : ‖f z‖ < 1 := by simpa using m.mf hz
  have h2 : 1 - ε < ‖f z‖ := by
    by_contra hcon
    exact hz2 ⟨f z, by simpa using hcon, m.gf z hz⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The behaviour of the conformal map at a regular boundary point. -/
structure LocalData (D : Set ℂ) (σ : ℝ → ℂ) (f g : ℂ → ℂ) (τ : ℝ) (δ : ℝ) (χ G : ℂ → ℂ) :
    Prop where
  pos : 0 < δ
  dχ : DifferentiableOn ℂ χ (ball (τ : ℂ) δ)
  iχ : InjOn χ (ball (τ : ℂ) δ)
  χσ : ∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → χ x = σ x
  χD : ∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → χ z ∈ D
  χD' : ∀ z ∈ ball (τ : ℂ) δ, z.im < 0 → χ z ∉ D
  dG : DifferentiableOn ℂ G (ball (τ : ℂ) δ)
  eq : ∀ z ∈ ball (τ : ℂ) δ, 0 < z.im → f (χ z) = exp (I * G z)
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → (G x).im = 0
  deriv : ∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) δ → ∃ d : ℝ, 0 < d ∧ HasDerivAt G d x
  tendsto_f : Tendsto f (𝓝[D] (σ τ)) (𝓝 (exp (I * G τ)))
  tendsto_g : Tendsto g (𝓝[ball 0 1] (exp (I * G τ))) (𝓝 (σ τ))

theorem RegularAt.localData (hD : ∀ τ, σ τ ∉ D) (m : DiscMap D f g) {τ : ℝ}
    (hr : RegularAt D σ τ) : ∃ δ χ G, LocalData D σ f g τ δ χ G := by
  obtain ⟨r, hr0, χ, h1, h2, h3, h4, h5⟩ := hr
  have hτ : (τ : ℂ) ∈ ball (τ : ℂ) r := mem_ball_self hr0
  have hχc : ∀ z ∈ ball (τ : ℂ) r, ContinuousAt χ z := fun z hz =>
    h1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  have hbd : ∀ x : ℝ, (x : ℂ) ∈ ball (τ : ℂ) r →
      Tendsto (fun z => ‖f (χ z)‖) (𝓝[upper] x) (𝓝 1) := by
    intro x hx
    refine (m.norm_tendsto (p := σ x) (hD x)).comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hχc x hx).tendsto
      rw [h3 x hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx)]
        with z hz hz2 using h4 z hz2 hz
  obtain ⟨r', hr', hr'2⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ ball (τ : ℂ) r' ∩ upper, f (χ z) ≠ 0 := by
    have e1 := (hbd τ hτ).eventually (lt_mem_nhds (zero_lt_one))
    obtain ⟨s, hs, hs2⟩ := Metric.mem_nhdsWithin_iff.1 e1
    exact ⟨min s r, lt_min hs hr0, min_le_right _ _, fun z hz =>
      norm_pos_iff.1 (hs2 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)⟩
  have hsub : ball (τ : ℂ) r' ⊆ ball (τ : ℂ) r := ball_subset_ball hr'2.1
  have hmaps : MapsTo χ (ball (τ : ℂ) r' ∩ upper) D := fun z hz => h4 z (hsub hz.1) hz.2
  obtain ⟨δ, hδ, hδr, G, hG, hG1, hG2, hG3⟩ := schwarz_reflect (g := fun z => f (χ z)) hr'
    (m.df.comp (h1.mono (inter_subset_left.trans hsub)) hmaps) hr'2.2
    (fun z hz => by simpa using m.mf (hmaps hz)) (fun x hx => hbd x (hsub hx))
  have hδs : ball (τ : ℂ) δ ⊆ ball (τ : ℂ) r := (ball_subset_ball hδr).trans hsub
  have hτδ : (τ : ℂ) ∈ ball (τ : ℂ) δ := mem_ball_self hδ
  have hup : ∀ z ∈ ball (τ : ℂ) δ, χ z ∈ D → 0 < z.im := by
    intro z hz hzD
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd hzD (h5 z (hδs hz) h)
    · have hzx : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
      have := h3 z.re (by rw [hzx]; exact hδs hz)
      rw [hzx] at this
      rw [this] at hzD
      exact absurd hzD (hD _)
    · exact h
  refine ⟨δ, χ, G, hδ, h1.mono hδs, h2.mono hδs, fun x hx => h3 x (hδs hx),
    fun z hz => h4 z (hδs hz), fun z hz => h5 z (hδs hz), hG, fun z hz hz2 => (hG1 z hz hz2).1,
    fun x hx => (hG3 x hx).1, fun x hx => (hG3 x hx).2, ?_, ?_⟩
  · -- limit of `f`
    have hE : ContinuousAt (fun z => exp (I * G z)) τ := by
      have := hG.continuousOn.continuousAt (isOpen_ball.mem_nhds hτδ)
      fun_prop
    rw [← h3 τ hτ]
    intro s hs
    have e1 := (hE.eventually_mem hs).and (isOpen_ball.mem_nhds hτδ)
    have e2 := nhds_le_map_of_injOn isOpen_ball (h1.mono hδs) (h2.mono hδs) hτδ
      (image_mem_map e1)
    rw [mem_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds e2] with w hw hw2
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hw2
    rw [mem_preimage, (hG1 z hz2 (hup z hz2 hw)).1]
    exact hz1
  · -- limit of `g`
    obtain ⟨d, hd, hd2⟩ := (hG3 τ hτδ).2
    have hE : HasStrictDerivAt (fun z => exp (I * G z)) (exp (I * G τ) * (I * d)) τ := by
      have h6 : HasStrictDerivAt G d τ := by
        have := (hG.analyticAt (isOpen_ball.mem_nhds hτδ)).hasStrictDerivAt
        rwa [hd2.deriv] at this
      exact (h6.const_mul I).cexp
    have hne : exp (I * G τ) * (I * d) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) (mul_ne_zero I_ne_zero (by exact_mod_cast hd.ne'))
    have hm := hE.map_nhds_eq hne
    intro s hs
    rw [← h3 τ hτ] at hs
    have e1 := ((hχc τ hτ).eventually_mem hs).and (isOpen_ball.mem_nhds hτδ)
    have e2 := image_mem_map (m := fun z => exp (I * G z)) e1
    rw [hm] at e2
    rw [mem_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds e2] with y hy hy2
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy2
    have h7 : 0 < (G z).im := by
      have : ‖exp (I * G z)‖ < 1 := by simpa using hy
      rw [norm_exp, Real.exp_lt_one_iff] at this
      simpa using this
    have h8 : 0 < z.im := by
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact absurd h7 (not_lt.2 (hG2 z hz2 h).le)
      · have hzx : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
        have := (hG3 z.re (by rwa [hzx])).1
        rw [hzx] at this
        exact absurd h7 (by simp [this])
      · exact h
    rw [mem_preimage]
    simp only
    rw [← (hG1 z hz2 h8).1, m.gf _ (h4 z (hδs hz2) h8)]
    exact hz1

end ConstantinescuSewing
