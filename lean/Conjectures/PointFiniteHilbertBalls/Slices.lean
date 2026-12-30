import Conjectures.DisjointConvexTilings.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Slices of a sphere

`slices_miss_sphere` is Lemma 2 of `results/point-finite-hilbert-balls/PROOF.md`. Countably many
continuous linear functionals `f` on an infinite-dimensional real Hilbert space cut the slices
`{f ≥ 1}` from a sphere centred at `0`. If every point of the sphere lies in only finitely many
slices and every covered point lies in some `{g > 1}`, then the slices do not meet the sphere.

The written proof uses the gauge of a facet. Here the closed pieces of the facet are written as
intersections of half-spaces, and the gauge is not needed.
-/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace PointFiniteHilbertBalls

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Closed balls of a real Hilbert space are weakly compact. -/
lemma isCompact_weak_closedBall [CompleteSpace K] (r : ℝ) :
    DisjointConvexTilings.IsWeaklyCompact (closedBall (0 : K) r) := by
  have hcl : IsClosed (toWeakSpace ℝ K '' closedBall (0 : K) r) :=
    DisjointConvexTilings.isClosed_weak_image (convex_closedBall (0 : K) r) isClosed_closedBall
  rw [DisjointConvexTilings.IsWeaklyCompact, ← hcl.closure_eq]
  refine NormedSpace.isCompact_closure_of_isBounded ℝ K _ ?_ ?_
  · rw [preimage_image_eq _ (toWeakSpace ℝ K).injective]
    exact isBounded_closedBall
  · intro Λ _
    set L : (K →L[ℝ] ℝ) →L[ℝ] ℝ := WeakDual.toStrongDual Λ with hL
    let J : K →L[ℝ] (K →L[ℝ] ℝ) := innerSL ℝ
    let x : K := (InnerProductSpace.toDual ℝ K).symm (L.comp J)
    refine ⟨toWeakSpace ℝ K x, ?_⟩
    apply WeakDual.toStrongDual.injective
    rw [← hL]
    ext φ
    have h1 : φ = J ((InnerProductSpace.toDual ℝ K).symm φ) := by
      ext y
      change φ y = ⟪(InnerProductSpace.toDual ℝ K).symm φ, y⟫_ℝ
      rw [InnerProductSpace.toDual_symm_apply]
    have h2 : ⟪x, (InnerProductSpace.toDual ℝ K).symm φ⟫_ℝ
        = L (J ((InnerProductSpace.toDual ℝ K).symm φ)) := by
      simp [x]
    rw [← h1, real_inner_comm] at h2
    rw [← h2]
    simp [NormedSpace.inclusionInDoubleDualWeak]

/-- Finitely many continuous functionals on an infinite-dimensional space have a common nontrivial
zero. -/
lemma exists_ne_zero_forall_eq_zero (hK : ¬ FiniteDimensional ℝ K) {I : Set (K →L[ℝ] ℝ)}
    (hI : I.Finite) : ∃ w : K, w ≠ 0 ∧ ∀ φ ∈ I, φ w = 0 := by
  by_contra h
  push Not at h
  have := hI.to_subtype
  apply hK
  let T : K →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun φ => (φ.1 : K →ₗ[ℝ] ℝ)
  refine FiniteDimensional.of_injective T ?_
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hne
  obtain ⟨φ, hφ, h0⟩ := h w hne
  exact h0 (congrFun hw ⟨φ, hφ⟩)

/-- A weakly open set contains, with every point, a coset of the common kernel of finitely many
functionals. -/
lemma exists_finite_of_weak_open {O : Set (WeakSpace ℝ K)} (hO : IsOpen O) {v : K}
    (hv : toWeakSpace ℝ K v ∈ O) :
    ∃ I : Set (K →L[ℝ] ℝ), I.Finite ∧ ∀ x : K, (∀ φ ∈ I, φ x = φ v) → toWeakSpace ℝ K x ∈ O := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hW _ hv
  refine ⟨I, I.finite_toSet, fun x hx => hsub ?_⟩
  intro φ hφ
  have := (hu φ hφ).2
  have h : φ x = φ v := hx φ hφ
  change φ v ∈ u φ at this
  change φ x ∈ u φ
  rwa [h]

/-- **Lemma 2.** Let `F` be a countable set of continuous linear functionals on an
infinite-dimensional real Hilbert space. If at every point `x` with `‖x‖ = r` only finitely many
`f ∈ F` satisfy `f x ≥ 1`, and if some `g ∈ F` satisfies `g x > 1` whenever some `f ∈ F` satisfies
`f x ≥ 1`, then `f x < 1` for all `f ∈ F` and all such `x`. The written lemma also assumes that the
functionals are not zero, which is not needed. -/
theorem slices_miss_sphere [CompleteSpace K] (hK : ¬ FiniteDimensional ℝ K) {r : ℝ} (hr : 0 < r)
    {F : Set (K →L[ℝ] ℝ)} (hF : F.Countable)
    (h1 : ∀ x : K, ‖x‖ = r → {f ∈ F | 1 ≤ f x}.Finite)
    (h2 : ∀ x : K, ‖x‖ = r → (∃ f ∈ F, 1 ≤ f x) → ∃ g ∈ F, 1 < g x) :
    ∀ f ∈ F, ∀ x : K, ‖x‖ = r → f x < 1 := by
  -- boundedness
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ f ∈ F, ‖f‖ ≤ M := by
    have key : ∀ x : K, ‖x‖ = r → ∃ C : ℝ, ∀ f ∈ F, f x ≤ C := by
      intro x hx
      obtain ⟨C, hC⟩ := ((h1 x hx).image fun f => f x).bddAbove
      refine ⟨max C 1, fun f hf => ?_⟩
      by_cases h : 1 ≤ f x
      · exact (hC ⟨f, ⟨hf, h⟩, rfl⟩).trans (le_max_left _ _)
      · exact (not_le.1 h).le.trans (le_max_right _ _)
    obtain ⟨M, hM⟩ := banach_steinhaus (g := fun f : F => (f : K →L[ℝ] ℝ)) (fun x => by
      by_cases hx : x = 0
      · exact ⟨0, fun f => by simp [hx]⟩
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      set y := (r / ‖x‖) • x with hy
      have hyn : ‖y‖ = r := by
        rw [hy, norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
      obtain ⟨C, hC⟩ := key y hyn
      obtain ⟨C', hC'⟩ := key (-y) (by rw [norm_neg, hyn])
      have hxy : x = (‖x‖ / r) • y := by
        rw [hy, smul_smul]; field_simp; simp
      refine ⟨(‖x‖ / r) * max C C', fun f => ?_⟩
      rw [hxy, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), ← hxy]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.norm_eq_abs, abs_le]
      have a := hC _ f.2
      have b := hC' _ f.2
      rw [map_neg] at b
      exact ⟨by linarith [le_max_right C C'], a.trans (le_max_left _ _)⟩)
    exact ⟨M, fun f hf => hM ⟨f, hf⟩⟩
  -- statement (1): local finiteness inside the ball
  have fin1 : ∀ x : K, ‖x‖ < r → {f ∈ F | ‖x‖ / r < f x}.Finite := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine (h1 ((r / ‖x‖) • x) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp)).subset ?_
    rintro f ⟨hf, hfx⟩
    refine ⟨hf, ?_⟩
    rw [map_smul, smul_eq_mul]
    rw [div_lt_iff₀ hr] at hfx
    rw [div_mul_eq_mul_div, le_div_iff₀ hx']
    linarith
  have loc : ∀ x : K, ‖x‖ < r → ∀ᶠ z in 𝓝 x, ∀ f ∈ F, f x < 1 → f z < 1 := by
    intro x hx
    have e1 : ∀ᶠ z in 𝓝 x, ∀ f ∈ {f ∈ F | ‖x‖ / r < f x}, f x < 1 → f z < 1 := by
      rw [eventually_all_finite (fin1 x hx)]
      intro f _
      by_cases h : f x < 1
      · filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz _ using hz
      · exact Eventually.of_forall fun z h' => absurd h' h
    have hq : ‖x‖ / r < 1 := (div_lt_one hr).2 hx
    have e2 : ∀ᶠ z in 𝓝 x, ‖x‖ / r + M * ‖z - x‖ < 1 := by
      have : ContinuousAt (fun z => ‖x‖ / r + M * ‖z - x‖) x := by fun_prop
      exact this.eventually (gt_mem_nhds (by simpa using hq))
    filter_upwards [e1, e2] with z z1 z2 f hf hfx
    by_cases h : ‖x‖ / r < f x
    · exact z1 f ⟨hf, h⟩ hfx
    · have : f z = f x + f (z - x) := by simp
      have h3 := (le_abs_self _).trans (f.le_of_opNorm_le (hM f hf) (z - x))
      linarith [not_lt.1 h]
  -- the closure of `U`
  let P : K → Prop := fun x => ‖x‖ ≤ r ∧ ∀ f ∈ F, f x ≤ 1
  have hPc : IsClosed {x | P x} := by
    have : {x | P x} = {x | ‖x‖ ≤ r} ∩ ⋂ f ∈ F, {x | f x ≤ 1} := by ext x; simp [P]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_biInter fun f _ => isClosed_le f.continuous continuous_const)
  have hP2 : ∀ x, P x → ‖x‖ = r → ∀ f ∈ F, f x < 1 := by
    intro x hx hxr f hf
    by_contra h
    obtain ⟨g, hg, hgx⟩ := h2 x hxr ⟨f, hf, not_lt.1 h⟩
    exact absurd (hx.2 g hg) (not_le.2 hgx)
  -- last point of a ray
  have exit : ∀ x w : K, P x → w ≠ 0 → ∃ T : ℝ, 0 ≤ T ∧ P (x + T • w) ∧
      ∀ t, T < t → ¬ P (x + t • w) := by
    intro x w hx hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    let A : Set ℝ := {t | 0 ≤ t ∧ P (x + t • w)}
    have hAc : IsClosed A :=
      (isClosed_le continuous_const continuous_id).inter
        (hPc.preimage (f := fun t : ℝ => x + t • w) (by fun_prop))
    have hAb : BddAbove A := by
      refine ⟨(r + ‖x‖) / ‖w‖, ?_⟩
      rintro t ⟨ht, hPt⟩
      rw [le_div_iff₀ hw']
      have : ‖t • w‖ ≤ ‖x + t • w‖ + ‖x‖ := by
        calc ‖t • w‖ = ‖(x + t • w) - x‖ := by simp
          _ ≤ _ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg ht] at this
      linarith [hPt.1]
    have h0 : (0 : ℝ) ∈ A := ⟨le_rfl, by simpa using hx⟩
    have hs := hAc.csSup_mem ⟨0, h0⟩ hAb
    refine ⟨sSup A, hs.1, hs.2, fun t ht hPt => ?_⟩
    exact absurd (le_csSup hAb ⟨hs.1.trans ht.le, hPt⟩) (not_le.2 ht)
  -- the end of a ray inside the open ball lies on a facet
  have extend : ∀ x w : K, ‖x‖ < r → (∀ f ∈ F, f x < 1 ∨ (f x = 1 ∧ f w = 0)) →
      ∃ t : ℝ, 0 < t ∧ P (x + t • w) := by
    intro x w hx h
    have hc : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t • w := by fun_prop
      simpa using this.tendsto 0
    have e1 := hc.eventually (loc x hx)
    have e2 := hc.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hx))
    have e3 := ((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := e3.exists
    refine ⟨t, t3, t2.le, fun f hf => ?_⟩
    rcases h f hf with h | ⟨h, h'⟩
    · exact (t1 f hf h).le
    · simp [h, h']
  -- suppose that the lemma fails
  by_contra hcon
  push Not at hcon
  obtain ⟨f₀, hf₀, x₀, hx₀, hfx₀⟩ := hcon
  obtain ⟨g, hg, hgx⟩ := h2 x₀ hx₀ ⟨f₀, hf₀, hfx₀⟩
  have hP0 : P 0 := ⟨by simpa using hr.le, fun f _ => by simp⟩
  have hx₀0 : x₀ ≠ 0 := by rintro rfl; simp at hx₀; linarith
  -- a point `y` on the boundary of `U`
  obtain ⟨y, hyr, hyP, f', hf', hf'y⟩ :
      ∃ y : K, ‖y‖ < r ∧ P y ∧ ∃ f ∈ F, f y = 1 := by
    obtain ⟨T, hT, hPT, hmax⟩ := exit 0 x₀ hP0 hx₀0
    rw [zero_add] at hPT
    have hT1 : T < 1 := by
      have := hPT.2 g hg
      rw [map_smul, smul_eq_mul] at this
      by_contra h
      nlinarith [not_lt.1 h]
    have hTr : ‖T • x₀‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hT, hx₀]; nlinarith
    refine ⟨T • x₀, hTr, hPT, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨t, ht, hPt⟩ := extend (T • x₀) x₀ hTr
      fun f hf => Or.inl (lt_of_le_of_ne (hPT.2 f hf) (h f hf))
    exact hmax (T + t) (by linarith) (by rwa [zero_add, add_smul])
  -- a functional `f₁` and a point `y'` where only `f₁` equals `1`
  have hJ : {f ∈ F | f y = 1}.Finite := (fin1 y hyr).subset fun f hf =>
    ⟨hf.1, by rw [hf.2]; exact (div_lt_one hr).2 hyr⟩
  obtain ⟨f₁, ⟨hf₁, hf₁y⟩, hf₁max⟩ := exists_max_image _ (fun f : K →L[ℝ] ℝ => ‖f‖) hJ
    ⟨f', hf', hf'y⟩
  obtain ⟨y', hy'r, hy'1, hy'F⟩ : ∃ y' : K, ‖y'‖ < r ∧ f₁ y' = 1 ∧
      ∀ f ∈ F, f ≠ f₁ → f y' < 1 := by
    let v : K := (InnerProductSpace.toDual ℝ K).symm f₁
    have hv1 : f₁ v = ‖f₁‖ ^ 2 := by
      have : ⟪v, v⟫_ℝ = f₁ v := InnerProductSpace.toDual_symm_apply
      rw [← this, real_inner_self_eq_norm_sq]; simp [v]
    have hv : ∀ f ∈ F, f y = 1 → f ≠ f₁ → f v < f₁ v := by
      intro f hf hfy hne
      let a : K := (InnerProductSpace.toDual ℝ K).symm f
      have ha : ⟪a, v⟫_ℝ = f v := by simp [a]
      have hna : ‖a‖ = ‖f‖ := by simp [a]
      have hnv : ‖v‖ = ‖f₁‖ := by simp [v]
      have hav : a - v ≠ 0 := by
        intro h
        apply hne
        exact (InnerProductSpace.toDual ℝ K).symm.injective (sub_eq_zero.1 h)
      have hpos : 0 < ‖a - v‖ ^ 2 := by have := norm_pos_iff.2 hav; positivity
      rw [norm_sub_sq_real, ha, hna, hnv] at hpos
      have hle : ‖f‖ ≤ ‖f₁‖ := hf₁max f ⟨hf, hfy⟩
      have : ‖f‖ ^ 2 ≤ ‖f₁‖ ^ 2 := by gcongr
      rw [hv1]; linarith
    let w : K := v - f₁ v • y
    have hc : Tendsto (fun t : ℝ => y + t • w) (𝓝 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t • w := by fun_prop
      simpa using this.tendsto 0
    have e1 := hc.eventually (loc y hyr)
    have e2 := hc.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hyr))
    have e3 := ((e1.and e2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := e3.exists
    have t3' : 0 < t := t3
    refine ⟨y + t • w, t2, by simp [w, hf₁y], fun f hf hne => ?_⟩
    rcases (hyP.2 f hf).lt_or_eq with h | h
    · exact t1 f hf h
    · have := hv f hf h hne
      have e : f (y + t • w) = 1 + t * (f v - f₁ v) := by simp [w, h]
      rw [e]; nlinarith
  have hy'P : P y' := ⟨hy'r.le, fun f hf => by
    by_cases h : f = f₁
    · rw [h, hy'1]
    · exact (hy'F f hf h).le⟩
  -- the facet
  let C : Set K := {x | P x ∧ f₁ x = 1}
  have hCr : ∀ x ∈ C, ‖x‖ < r := fun x hx =>
    lt_of_le_of_ne hx.1.1 fun h => (hP2 x hx.1 h f₁ hf₁).ne hx.2
  have exitC : ∀ x ∈ C, ∀ w : K, w ≠ 0 → f₁ w = 0 →
      ∃ T : ℝ, 0 ≤ T ∧ x + T • w ∈ C ∧ ∃ h ∈ F, h ≠ f₁ ∧ h (x + T • w) = 1 := by
    intro x hx w hw hw0
    obtain ⟨T, hT, hPT, hmax⟩ := exit x w hx.1 hw
    have hTC : x + T • w ∈ C := ⟨hPT, by simp [hx.2, hw0]⟩
    refine ⟨T, hT, hTC, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨t, ht, hPt⟩ := extend (x + T • w) w (hCr _ hTC) fun f hf => by
      by_cases hff : f = f₁
      · exact Or.inr ⟨hff ▸ hTC.2, hff ▸ hw0⟩
      · exact Or.inl (lt_of_le_of_ne (hPT.2 f hf) (h f hf hff))
    exact hmax (T + t) (by linarith) (by rwa [add_smul, ← add_assoc])
  -- the closed pieces of the facet
  let G : (K →L[ℝ] ℝ) → K → ℝ := fun f x => (f x - f y') / (1 - f y')
  have hG1 : ∀ f ∈ F, f ≠ f₁ → ∀ x ∈ C, G f x ≤ 1 := by
    intro f hf hne x hx
    have := hy'F f hf hne
    rw [div_le_one (by linarith)]
    linarith [hx.1.2 f hf]
  have hGadd : ∀ f x w, G f (x + w) = G f x + f w / (1 - f y') := by
    intro f x w; simp only [G, map_add]; ring
  let F' : Set (K →L[ℝ] ℝ) := F \ {f₁}
  have hF' : F'.Countable := hF.mono sdiff_subset
  let Φ : F' → Set K := fun f => {x | ∀ h ∈ F', G h x ≤ G f.1 x}
  have hcover : ∀ x ∈ C, ∃ f : F', x ∈ Φ f := by
    intro x hx
    by_cases hxy : x = y'
    · obtain ⟨w, hw, hw0⟩ := exists_ne_zero_forall_eq_zero hK (finite_singleton f₁)
      obtain ⟨T, _, _, h, hh, hne, _⟩ := exitC x hx w hw (hw0 f₁ rfl)
      exact ⟨⟨h, hh, hne⟩, fun k _ => by simp [G, hxy]⟩
    · have hy'C : y' ∈ C := ⟨hy'P, hy'1⟩
      obtain ⟨T, hT, hTC, f, hf, hne, hf1⟩ := exitC y' hy'C (x - y') (sub_ne_zero.2 hxy)
        (by simp [hx.2, hy'1])
      have hGf : ∀ k : K →L[ℝ] ℝ, G k (y' + T • (x - y')) = T * G k x := by
        intro k; simp only [G, map_add, map_smul, map_sub, smul_eq_mul]; ring
      have hf1' : G f (y' + T • (x - y')) = 1 := by
        have := hy'F f hf hne
        simp only [G, hf1]
        exact div_self (by linarith)
      have hT0 : 0 < T := by
        refine hT.lt_of_ne fun h => ?_
        rw [hGf, ← h, zero_mul] at hf1'
        exact zero_ne_one hf1'
      refine ⟨⟨f, hf, hne⟩, fun k hk => ?_⟩
      have := hG1 k hk.1 hk.2 _ hTC
      rw [← hf1', hGf, hGf] at this
      exact le_of_mul_le_mul_left this hT0
  -- weak topology
  have hCconv : Convex ℝ {x | f₁ x = 1 ∧ ∀ f ∈ F, f x ≤ 1} := by
    intro a ha b hb s t hs ht hst
    refine ⟨by simp [ha.1, hb.1, hst], fun f hf => ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [ha.2 f hf, hb.2 f hf]
  have hCcl : IsClosed {x | f₁ x = 1 ∧ ∀ f ∈ F, f x ≤ 1} := by
    have : {x | f₁ x = 1 ∧ ∀ f ∈ F, f x ≤ 1} = {x | f₁ x = 1} ∩ ⋂ f ∈ F, {x | f x ≤ 1} := by
      ext x; simp
    rw [this]
    exact (isClosed_eq f₁.continuous continuous_const).inter
      (isClosed_biInter fun f _ => isClosed_le f.continuous continuous_const)
  have hCw : IsCompact (toWeakSpace ℝ K '' C) := by
    have := (isCompact_weak_closedBall (K := K) r).inter_convex hCconv hCcl
    have hCe : C = closedBall 0 r ∩ {x | f₁ x = 1 ∧ ∀ f ∈ F, f x ≤ 1} := by
      ext x; simp [C, P]; tauto
    rw [hCe]
    exact this
  let X := toWeakSpace ℝ K '' C
  have : CompactSpace X := isCompact_iff_compactSpace.1 hCw
  have : Nonempty X := ⟨⟨_, y', ⟨hy'P, hy'1⟩, rfl⟩⟩
  have : Countable F' := hF'.to_subtype
  have hGc : ∀ f, Continuous fun x : WeakSpace ℝ K => G f ((toWeakSpace ℝ K).symm x) := fun f =>
    ((DisjointConvexTilings.continuous_weak_apply f).sub continuous_const).div_const _
  obtain ⟨f, x₁, hx₁⟩ := nonempty_interior_of_iUnion_of_closed (X := X)
    (f := fun f : F' => {x : X | (toWeakSpace ℝ K).symm x.1 ∈ Φ f})
    (fun f => by
      have : {x : X | (toWeakSpace ℝ K).symm x.1 ∈ Φ f} = ⋂ h ∈ F',
          {x : X | G h ((toWeakSpace ℝ K).symm x.1) ≤ G f.1 ((toWeakSpace ℝ K).symm x.1)} := by
        ext x; simp [Φ]
      rw [this]
      exact isClosed_biInter fun h _ => isClosed_le ((hGc h).comp continuous_subtype_val)
        ((hGc f).comp continuous_subtype_val))
    (by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨_, x, hx, rfl⟩ := x
      obtain ⟨f, hf⟩ := hcover x hx
      exact ⟨f, by simpa using hf⟩)
  obtain ⟨O', hO'sub, hO', hx₁O⟩ := mem_interior.1 hx₁
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hO'
  obtain ⟨_, x, hx, rfl⟩ := x₁
  have hxO : toWeakSpace ℝ K x ∈ O := hx₁O
  have hOΦ : ∀ z ∈ C, toWeakSpace ℝ K z ∈ O → z ∈ Φ f := by
    intro z hz hzO
    simpa using hO'sub (a := ⟨_, z, hz, rfl⟩) hzO
  have hff := hy'F f.1 f.2.1 f.2.2
  -- a point `v` of `O` in the relative interior of the facet
  obtain ⟨v, hvO, hvC, hv⟩ : ∃ v : K, toWeakSpace ℝ K v ∈ O ∧ v ∈ C ∧ G f.1 v < 1 := by
    have hc : Continuous fun t : ℝ => toWeakSpace ℝ K (x + t • (y' - x)) :=
      (toWeakSpaceCLM ℝ K).continuous.comp (by fun_prop)
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), toWeakSpace ℝ K (x + t • (y' - x)) ∈ O :=
      hc.continuousAt.eventually (hO.mem_nhds (by simpa using hxO))
    have e2 := (e1.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, t1, t2, t3⟩ := e2.exists
    have ex : x + t • (y' - x) = (1 - t) • x + t • y' := by
      rw [smul_sub, sub_smul, one_smul]; abel
    refine ⟨_, t1, ⟨⟨?_, fun k hk => ?_⟩, ?_⟩, ?_⟩
    · rw [ex]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg t2.le]
      nlinarith [hx.1.1]
    · rw [ex]; simp only [map_add, map_smul, smul_eq_mul]
      nlinarith [hx.1.2 k hk, hy'P.2 k hk]
    · rw [ex]; simp [hx.2, hy'1]
    · have e : G f.1 (x + t • (y' - x)) = (1 - t) * G f.1 x := by
        simp only [G, map_add, map_smul, map_sub, smul_eq_mul]; ring
      have := hG1 f.1 f.2.1 f.2.2 x hx
      rw [e]; nlinarith
  obtain ⟨I, hI, hIO⟩ := exists_finite_of_weak_open hO hvO
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_forall_eq_zero hK ((hI.insert f.1).insert f₁)
  obtain ⟨T, _, hTC, h, hh, hne, hh1⟩ := exitC v hvC w hw (hw0 _ (mem_insert _ _))
  have hfw : f.1 w = 0 := hw0 _ (mem_insert_of_mem _ (mem_insert _ _))
  have := hOΦ _ hTC (hIO _ fun φ hφ => by
    simp [hw0 φ (mem_insert_of_mem _ (mem_insert_of_mem _ hφ))]) h ⟨hh, hne⟩
  rw [hGadd f.1, map_smul, hfw] at this
  have hh' := hy'F h hh hne
  have e : G h (v + T • w) = 1 := by
    simp only [G, hh1]; exact div_self (by linarith)
  rw [e] at this
  simp at this
  linarith

end PointFiniteHilbertBalls
