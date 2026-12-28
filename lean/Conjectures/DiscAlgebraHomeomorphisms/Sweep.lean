import Conjectures.DiscAlgebraHomeomorphisms.RadialLimits
import Conjectures.DiscAlgebraHomeomorphisms.Uniqueness
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Boundary limits of the homeomorphism in Stoïlow's factorisation

Let `e` be a homeomorphism of the open unit disc onto itself and `f` a nonconstant bounded
holomorphic function such that `f ∘ e` extends continuously to the closed disc.  Then `e` has a limit
at each point of the circle.  The topological part is a sweeping lemma: a shrinking family of
connected sets near the circle that accumulates at two points of the circle meets all radii in some
fixed arc.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace DiscAlgebraHomeomorphisms

/-- The point of the circle with angle `t`, as a complex number. -/
local notation "𝐞" t => Complex.exp (((t : ℝ) : ℂ) * Complex.I)

/-- A connected set in the punctured plane that misses the ray of angle `θ₁` and comes close to the
points of angles `b` and `a + 2π`, where `a < θ₁ < b < a + 2π`, meets all rays with an angle between
`b + κ` and `a + 2π - κ`. -/
theorem sweep_of_miss {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∉ S) {a b θ₁ κ : ℝ}
    (hκ : 0 < κ) (h1 : a < θ₁) (h2 : θ₁ < b) (h3 : b < a + 2 * π) (ha : (𝐞 a) ∈ closure S)
    (hb : (𝐞 b) ∈ closure S) (hmiss : ∀ ρ : ℝ, 0 < ρ → (ρ : ℂ) * (𝐞 θ₁) ∉ S) :
    ∀ θ ∈ Ioo (b + κ) (a + 2 * π - κ), ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (𝐞 θ) ∈ S := by
  let u : ℂ := 𝐞 (-(θ₁ + π))
  let A : ℂ → ℝ := fun w => (w * u).arg + (θ₁ + π)
  have hu : ∀ t : ℝ, (𝐞 t) * u = 𝐞 (t - (θ₁ + π)) := fun t => by
    simp only [u]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hAe : ∀ t ∈ Ioo θ₁ (θ₁ + 2 * π), (𝐞 t) * u ∈ Complex.slitPlane ∧ A (𝐞 t) = t := by
    intro t ht
    have harg : (𝐞 (t - (θ₁ + π))).arg = t - (θ₁ + π) :=
      Complex.arg_exp_mul_I _ |>.trans ((toIocMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨?_, by simp only [A]; rw [hu, harg]; ring⟩
    rw [hu, Complex.mem_slitPlane_iff_arg, harg]
    exact ⟨by linarith [ht.2], Complex.exp_ne_zero _⟩
  have hslit : ∀ w ∈ S, w * u ∈ Complex.slitPlane := by
    intro w hw
    have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => ?_, mul_ne_zero hw0 (Complex.exp_ne_zero _)⟩
    refine hmiss ‖w‖ (norm_pos_iff.2 hw0) ?_
    have h4 := Complex.norm_mul_exp_arg_mul_I (w * u)
    rw [harg, norm_mul, norm_e, mul_one] at h4
    have h5 : u * (𝐞 (θ₁ + π)) = 1 := by
      simp only [u]; rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h6 : (‖w‖ : ℂ) * (𝐞 θ₁) = w := by
      calc (‖w‖ : ℂ) * (𝐞 θ₁) = (‖w‖ : ℂ) * ((𝐞 π) * 𝐞 (θ₁ + π)) := by
            rw [← Complex.exp_add]
            have : (π : ℂ) * Complex.I + ((θ₁ + π : ℝ) : ℂ) * Complex.I =
              (θ₁ : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
            rw [this, Complex.exp_periodic]
        _ = w * (u * 𝐞 (θ₁ + π)) := by rw [← mul_assoc, h4, mul_assoc]
        _ = w := by rw [h5, mul_one]
    rw [h6]; exact hw
  have hAc : ∀ w, w * u ∈ Complex.slitPlane → ContinuousAt A w := fun w hw =>
    ((Complex.continuousAt_arg hw).comp (f := fun w => w * u) (by fun_prop)).add_const _
  have hAS : ContinuousOn A S := fun w hw => (hAc w (hslit w hw)).continuousWithinAt
  have hcon : OrdConnected (A '' S) := (hS.image A hAS).ordConnected
  have hbA := hAe b ⟨h2, by linarith⟩
  have haA := hAe (a + 2 * π) ⟨by linarith, by linarith⟩
  rw [e_add_two_pi] at haA
  obtain ⟨w₁, hw₁, hw₁S⟩ := mem_closure_iff_nhds.1 hb _
    ((hAc _ hbA.1).eventually_lt_const (show A (𝐞 b) < b + κ by rw [hbA.2]; linarith))
  obtain ⟨w₂, hw₂, hw₂S⟩ := mem_closure_iff_nhds.1 ha _
    ((hAc _ haA.1).eventually_const_lt (show a + 2 * π - κ < A (𝐞 a) by rw [haA.2]; linarith))
  intro θ hθ
  obtain ⟨w, hw, hwθ⟩ := hcon.out ⟨w₁, hw₁S, rfl⟩ ⟨w₂, hw₂S, rfl⟩
    (show θ ∈ Icc (A w₁) (A w₂) from ⟨(lt_trans hw₁ hθ.1).le, (lt_trans hθ.2 hw₂).le⟩)
  have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
  refine ⟨‖w‖, norm_pos_iff.2 hw0, ?_⟩
  have h4 := Complex.norm_mul_exp_arg_mul_I (w * u)
  have h5 : (w * u).arg = θ - (θ₁ + π) := by simp only [A] at hwθ; linarith
  rw [h5, norm_mul, norm_e, mul_one, ← hu, ← mul_assoc] at h4
  rw [mul_right_cancel₀ (Complex.exp_ne_zero _) h4]
  exact hw

/-- **Sweeping lemma.** Let `S r` be connected sets that shrink with `r` and approach the unit
circle as `r → 0`.  If two different points of the circle are in the closure of every `S r`, then
every `S r` meets all rays whose angle lies in a fixed interval. -/
theorem exists_swept_arc {S : ℝ → Set ℂ} (hS : ∀ r > 0, IsPreconnected (S r))
    (hmono : ∀ r r', r ≤ r' → S r ⊆ S r') (hlim : ∀ ρ < 1, ∃ r > 0, ∀ w ∈ S r, ρ < ‖w‖)
    {η₁ η₂ : ℂ} (hη₁ : ‖η₁‖ = 1) (hη₂ : ‖η₂‖ = 1) (hne : η₁ ≠ η₂)
    (h1 : ∀ r > 0, η₁ ∈ closure (S r)) (h2 : ∀ r > 0, η₂ ∈ closure (S r)) :
    ∃ p q : ℝ, p < q ∧ ∀ r > 0, ∀ θ ∈ Ioo p q, ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (𝐞 θ) ∈ S r := by
  have hπ := Real.pi_pos
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, (𝐞 a) = η₁ := ⟨η₁.arg, by
    have := Complex.norm_mul_exp_arg_mul_I η₁
    rwa [hη₁, Complex.ofReal_one, one_mul] at this⟩
  obtain ⟨b, hba, rfl⟩ : ∃ b ∈ Ico a (a + 2 * π), (𝐞 b) = η₂ := by
    have hper : Function.Periodic (fun t => 𝐞 t) (2 * π) := e_add_two_pi
    obtain ⟨b, hb, hbe⟩ := hper.exists_mem_Ico Real.two_pi_pos η₂.arg a
    refine ⟨b, hb, hbe.symm.trans ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I η₂
    rwa [hη₂, Complex.ofReal_one, one_mul] at this
  have hab : a < b := lt_of_le_of_ne hba.1 fun h => hne (by rw [h])
  have hb2 := hba.2
  set κ := min (b - a) (a + 2 * π - b) / 4 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < min (b - a) (a + 2 * π - b) := lt_min (by linarith) (by linarith)
    positivity
  have hκ1 : 4 * κ ≤ b - a := by rw [hκ]; linarith [min_le_left (b - a) (a + 2 * π - b)]
  have hκ2 : 4 * κ ≤ a + 2 * π - b := by
    rw [hκ]; linarith [min_le_right (b - a) (a + 2 * π - b)]
  obtain ⟨r₁, hr₁, hr₁S⟩ := hlim 0 one_pos
  by_cases hall : ∀ r > 0, ∀ θ ∈ Ioo (a + κ) (b - κ), ∃ ρ : ℝ, 0 < ρ ∧ (ρ : ℂ) * (𝐞 θ) ∈ S r
  · exact ⟨a + κ, b - κ, by linarith, hall⟩
  push Not at hall
  obtain ⟨r₀, hr₀, θ₁, hθ₁, hmiss⟩ := hall
  refine ⟨b + κ, a + 2 * π - κ, by linarith, fun r hr θ hθ => ?_⟩
  set r' := min r (min r₀ r₁) with hr'
  have hr'0 : 0 < r' := lt_min hr (lt_min hr₀ hr₁)
  have hr'r₀ : r' ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr'r₁ : r' ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, h⟩ := sweep_of_miss (hS r' hr'0)
    (fun h => by simpa using hr₁S 0 (hmono _ _ hr'r₁ h)) hκ0 (by linarith [hθ₁.1])
    (by linarith [hθ₁.2]) hb2 (h1 r' hr'0) (h2 r' hr'0)
    (fun ρ hρ h => hmiss ρ hρ (hmono _ _ hr'r₀ h)) θ hθ
  exact ⟨ρ, hρ, hmono _ _ (min_le_left _ _) h⟩

/-! ### Homeomorphisms of the open disc -/

section homeo

variable {e : OpenPartialHomeomorph ℂ ℂ}

/-- A homeomorphism of the disc is proper. -/
theorem homeo_proper (hs : e.source = ball 0 1) (ht : e.target = ball 0 1) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ ρ' < 1, ∀ z ∈ ball (0 : ℂ) 1, ρ' ≤ ‖z‖ → ρ < ‖e z‖ := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ e.target := by rw [ht]; exact closedBall_subset_ball hρ
  have hK : IsCompact (e.symm '' closedBall 0 ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hKs : e.symm '' closedBall 0 ρ ⊆ ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩; rw [← hs]; exact e.map_target (hsub hw)
  obtain ⟨ρ', hρ', hsub'⟩ := exists_lt_subset_ball hK.isClosed hKs
  refine ⟨ρ', hρ', fun z hz hzρ => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : z ∈ e.symm '' closedBall 0 ρ :=
    ⟨e z, mem_closedBall_zero_iff.2 hcon, e.left_inv (by rw [hs]; exact hz)⟩
  exact (mem_ball_zero_iff.1 (hsub' h1)).not_ge hzρ

/-- The images of small half-neighbourhoods of a boundary point. -/
def nearImage (e : OpenPartialHomeomorph ℂ ℂ) (ζ : ℂ) (r : ℝ) : Set ℂ :=
  e '' (ball 0 1 ∩ ball ζ r)

theorem nearImage_mono (ζ : ℂ) {r r' : ℝ} (h : r ≤ r') : nearImage e ζ r ⊆ nearImage e ζ r' :=
  image_mono (inter_subset_inter_right _ (ball_subset_ball h))

theorem nearImage_preconnected (hs : e.source = ball 0 1) (ζ : ℂ) (r : ℝ) :
    IsPreconnected (nearImage e ζ r) :=
  ((convex_ball (0 : ℂ) 1).inter (convex_ball ζ r)).isPreconnected.image _
    (e.continuousOn.mono (by rw [hs]; exact inter_subset_left))

theorem nearImage_norm (hs : e.source = ball 0 1) (ht : e.target = ball 0 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ρ : ℝ} (hρ : ρ < 1) : ∃ r > 0, ∀ w ∈ nearImage e ζ r, ρ < ‖w‖ := by
  obtain ⟨ρ', hρ', h⟩ := homeo_proper hs ht hρ
  refine ⟨1 - ρ', by linarith, ?_⟩
  rintro _ ⟨z, ⟨hz, hzζ⟩, rfl⟩
  refine h z hz ?_
  have h1 := norm_sub_norm_le ζ z
  rw [mem_ball_iff_norm, norm_sub_rev] at hzζ
  rw [hζ] at h1; linarith

theorem nearImage_subset (hs : e.source = ball 0 1) (ht : e.target = ball 0 1) (ζ : ℂ) (r : ℝ) :
    nearImage e ζ r ⊆ ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [← ht]; exact e.map_source (by rw [hs]; exact hz.1)

/-- A point that is in the closure of all images is on the circle. -/
theorem norm_eq_one_of_mem_closure (hs : e.source = ball 0 1) (ht : e.target = ball 0 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {y : ℂ} (hy : ∀ r > 0, y ∈ closure (nearImage e ζ r)) : ‖y‖ = 1 := by
  refine le_antisymm ?_ (le_of_forall_lt fun ρ hρ => ?_)
  · have h1 := closure_mono (nearImage_subset hs ht ζ 1) (hy 1 one_pos)
    rw [closure_ball _ one_ne_zero] at h1
    exact mem_closedBall_zero_iff.1 h1
  · obtain ⟨ρ', hρρ', hρ'⟩ := exists_between hρ
    obtain ⟨r, hr, h⟩ := nearImage_norm hs ht hζ hρ'
    have h1 : closure (nearImage e ζ r) ⊆ {w | ρ' ≤ ‖w‖} :=
      closure_minimal (fun w hw => (h w hw).le) (isClosed_le continuous_const continuous_norm)
    exact hρρ'.trans_le (h1 (hy r hr))

theorem ball_neBot {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.2 hζ.le

theorem nearImage_mem {ζ : ℂ} {r : ℝ} (hr : 0 < r) :
    nearImage e ζ r ∈ map e (𝓝[ball (0 : ℂ) 1] ζ) :=
  image_mem_map (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)))

/-- **Step 2.** The homeomorphism has a limit at each point of the circle. -/
theorem exists_boundary_limit (hs : e.source = ball 0 1) (ht : e.target = ball 0 1) {f F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hne : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) 1, f z = c)
    (hF : ContinuousOn F (closedBall 0 1)) (hFf : ∀ z ∈ ball (0 : ℂ) 1, F z = f (e z)) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : ∃ y, Tendsto e (𝓝[ball 0 1] ζ) (𝓝 y) := by
  have hNB := ball_neBot hζ
  have hmem : closedBall (0 : ℂ) 1 ∈ map e (𝓝[ball (0 : ℂ) 1] ζ) :=
    mem_of_superset (nearImage_mem one_pos)
      ((nearImage_subset hs ht ζ 1).trans ball_subset_closedBall)
  have hK := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨y, -, hy⟩ := hK.exists_clusterPt (f := map e (𝓝[ball (0 : ℂ) 1] ζ))
    (le_principal_iff.2 hmem)
  refine ⟨y, hK.le_nhds_of_unique_clusterPt hmem fun y' _ hy' => ?_⟩
  by_contra hyy
  have hcl : ∀ x, ClusterPt x (map e (𝓝[ball (0 : ℂ) 1] ζ)) →
      ∀ r > 0, x ∈ closure (nearImage e ζ r) := fun x hx r hr =>
    mem_closure_iff_clusterPt.2 (hx.mono (le_principal_iff.2 (nearImage_mem hr)))
  obtain ⟨p, q, hpq, hsw⟩ := exists_swept_arc (S := nearImage e ζ)
    (fun r _ => nearImage_preconnected hs ζ r) (fun r r' h => nearImage_mono ζ h)
    (fun ρ hρ => nearImage_norm hs ht hζ hρ)
    (norm_eq_one_of_mem_closure hs ht hζ (hcl y' hy'))
    (norm_eq_one_of_mem_closure hs ht hζ (hcl y hy)) hyy (hcl y' hy') (hcl y hy)
  -- `f` is bounded
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  have hfM : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M := fun w hw => by
    have hw' : w ∈ e.target := by rw [ht]; exact hw
    have hz : e.symm w ∈ ball (0 : ℂ) 1 := by rw [← hs]; exact e.map_target hw'
    have := hM _ (ball_subset_closedBall hz)
    rwa [hFf _ hz, e.right_inv hw'] at this
  refine hne ⟨F ζ, fun z hz => sub_eq_zero.1 (eq_zero_of_radial_zero (u := fun z => f z - F ζ)
    (hf.sub_const _) (M := M + ‖F ζ‖) (fun z hz => (norm_sub_le _ _).trans
      (add_le_add_left (hfM z hz) _)) hpq ?_ z hz)⟩
  filter_upwards [fatou hf hfM] with θ hθ hθpq
  obtain ⟨c, hc⟩ := hθ
  suffices h : c = F ζ by rw [← h]; simpa using hc.sub_const c
  by_contra hcne
  have hε : 0 < dist c (F ζ) / 2 := half_pos (dist_pos.2 hcne)
  obtain ⟨ρ₀, hρ₀, hρ₀c⟩ : ∃ ρ₀ < 1, ∀ ρ : ℝ, ρ₀ < ρ → ρ < 1 →
      dist (f (ρ * 𝐞 θ)) c < dist c (F ζ) / 2 := by
    obtain ⟨l, hl, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 ((Metric.tendsto_nhds.1 hc) _ hε)
    exact ⟨l, hl, fun ρ h1 h2 => h ⟨h1, h2⟩⟩
  obtain ⟨r₁, hr₁, hr₁S⟩ := nearImage_norm hs ht hζ hρ₀
  obtain ⟨r₂, hr₂, hr₂F⟩ := Metric.continuousWithinAt_iff.1
    (hF ζ (mem_closedBall_zero_iff.2 hζ.le)) _ hε
  obtain ⟨ρ, hρ, hρS⟩ := hsw (min r₁ r₂) (lt_min hr₁ hr₂) θ hθpq
  have hn : ‖(ρ : ℂ) * 𝐞 θ‖ = ρ := by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have h1 := hr₁S _ (nearImage_mono ζ (min_le_left _ _) hρS)
  have h2 := mem_ball_zero_iff.1 (nearImage_subset hs ht _ _ hρS)
  rw [hn] at h1 h2
  obtain ⟨z, ⟨hz, hzζ⟩, hze⟩ := hρS
  have h3 := hr₂F (ball_subset_closedBall hz) (lt_of_lt_of_le (mem_ball.1 hzζ) (min_le_right _ _))
  rw [hFf z hz, hze] at h3
  have h4 := hρ₀c ρ h1 h2
  have := dist_triangle_left c (F ζ) (f (ρ * 𝐞 θ))
  linarith

end homeo

end DiscAlgebraHomeomorphisms
