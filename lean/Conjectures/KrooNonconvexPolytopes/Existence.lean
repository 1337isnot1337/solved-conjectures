import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Conjectures.KrooNonconvexPolytopes.Basic

/-!
# Reentrant points exist

On every star-like polytope that is not convex there is a boundary point near which the gauge is
the minimum of two different linear functionals. The written proof argues that the gauge would
otherwise be convex along every line that avoids the cones of codimension two. Here the point is
found directly: on a generic segment on which the gauge is not convex, take the first point at
which the difference of the gauge and its chord is largest.
-/

open Set Filter Topology MeasureTheory

namespace KrooNonconvexPolytopes

variable {d : ℕ}

/-! ## Generic points -/

lemma ae_apply_ne_zero {f : (Fin d → ℝ) →L[ℝ] ℝ} (hf : f ≠ 0) :
    ∀ᵐ x : Fin d → ℝ, f x ≠ 0 := by
  have h : LinearMap.ker (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h
    exact hf (ContinuousLinearMap.ext fun x ↦ by simpa using congrArg (fun g ↦ g x) h)
  filter_upwards [compl_mem_ae_iff.2 (Measure.addHaar_submodule volume _ h)] with x hx h0
  exact hx h0

/-- An open condition can be met at a point where finitely many nonzero functionals do not
vanish. -/
lemma exists_generic {O : Set (Fin d → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {D : Set ((Fin d → ℝ) →L[ℝ] ℝ)} (hD : D.Finite) (h0 : ∀ f ∈ D, f ≠ 0) :
    ∃ x ∈ O, ∀ f ∈ D, f x ≠ 0 := by
  have h : ∀ᵐ x : Fin d → ℝ, ∀ f ∈ D, f x ≠ 0 :=
    (ae_ball_iff hD.countable).2 fun f hf ↦ ae_apply_ne_zero (h0 f hf)
  exact (Measure.dense_of_ae h).inter_open_nonempty O hO hne

/-! ## The gauge of a polytope is piecewise linear -/

/-- The gauge of a star-like polytope is a selection from finitely many linear functionals. -/
lemma exists_selection {K : Set (Fin d → ℝ)} (hK : IsStarLike K) (hne : K.Nonempty)
    (hP : IsPolytope K) :
    ∃ L : Set ((Fin d → ℝ) →L[ℝ] ℝ), L.Finite ∧ ∀ x, ∃ l ∈ L, gauge K x = l x := by
  obtain ⟨-, ι, κ, _, _, a, c, hKe⟩ := hP
  have hfr : ∀ y ∈ frontier K, ∃ i j, a i j ≠ 0 ∧ a i j y = c i j := by
    intro y hy
    by_contra! hcon
    rw [hK.isCompact.isClosed.frontier_eq] at hy
    have hyK := hy.1
    rw [hKe] at hyK
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyK
    rw [mem_iInter] at hi
    refine hy.2 (mem_interior_iff_mem_nhds.2 ?_)
    have h1 : ∀ᶠ z in 𝓝 y, ∀ j, a i j z ≤ c i j := by
      rw [eventually_all]
      intro j
      by_cases h0 : a i j = 0
      · refine Eventually.of_forall fun z ↦ ?_
        have h2 : a i j y ≤ c i j := hi j
        rw [h0] at h2 ⊢
        simpa using h2
      · have h2 : a i j y < c i j := lt_of_le_of_ne (hi j) (hcon i j h0)
        exact ((a i j).continuous.continuousAt.eventually_lt continuousAt_const h2).mono
          fun _ h ↦ h.le
    filter_upwards [h1] with z hz
    rw [hKe]
    exact mem_iUnion.2 ⟨i, mem_iInter.2 hz⟩
  set L : Set ((Fin d → ℝ) →L[ℝ] ℝ) :=
    insert 0 (range fun p : ι × κ ↦ (c p.1 p.2)⁻¹ • a p.1 p.2) with hL
  have hLf : L.Finite := (finite_range _).insert 0
  refine ⟨L, hLf, ?_⟩
  have hclosed : IsClosed (⋃ l ∈ L, {x | gauge K x = l x}) :=
    hLf.isClosed_biUnion fun l _ ↦ isClosed_eq (hK.continuous_gauge hne) l.continuous
  have hae : ∀ᵐ x : Fin d → ℝ, ∀ p : ι × κ, a p.1 p.2 ≠ 0 → a p.1 p.2 x ≠ 0 := by
    have : Countable (ι × κ) := Finite.to_countable
    rw [ae_all_iff]
    intro p
    by_cases h0 : a p.1 p.2 = 0
    · exact Eventually.of_forall fun _ h ↦ absurd h0 h
    · exact (ae_apply_ne_zero h0).mono fun _ h _ ↦ h
  have hdense : Dense (⋃ l ∈ L, {x | gauge K x = l x}) := by
    refine (Measure.dense_of_ae hae).mono fun x hx ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact mem_biUnion (mem_insert _ _) (by simp)
    have hp := hK.gauge_pos hne hx0
    obtain ⟨i, j, h0, h1⟩ := hfr _ (hK.inv_smul_mem_frontier hne hx0)
    refine mem_biUnion (mem_insert_of_mem _ (mem_range_self (i, j))) ?_
    have h2 := hx (i, j) h0
    rw [map_smul, smul_eq_mul] at h1
    simp only at h2
    change gauge K x = (c i j)⁻¹ • a i j x
    rw [← h1, smul_eq_mul]
    field_simp
  intro x
  have hx : x ∈ ⋃ l ∈ L, {x | gauge K x = l x} := by
    rw [← hclosed.closure_eq, hdense.closure_eq]; trivial
  simpa using hx

/-- A continuous selection from finitely many functions that differ at every point of a
preconnected set is one of these functions. -/
lemma selection_eq_on {S : Set (Fin d → ℝ)} (hS : IsPreconnected S) (hSne : S.Nonempty)
    {A : Set ((Fin d → ℝ) →L[ℝ] ℝ)} (hA : A.Finite) {p : (Fin d → ℝ) → ℝ} (hp : Continuous p)
    (h : ∀ u ∈ S, ∃ m ∈ A, p u = m u)
    (hd : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → ∀ u ∈ S, m u ≠ m' u) :
    ∃ m ∈ A, ∀ u ∈ S, p u = m u := by
  obtain ⟨u₀, hu₀⟩ := hSne
  obtain ⟨m, hm, hm0⟩ := h u₀ hu₀
  refine ⟨m, hm, ?_⟩
  by_contra! hcon
  obtain ⟨u₁, hu₁, hne⟩ := hcon
  have h1 : IsClosed {u | p u = m u} := isClosed_eq hp m.continuous
  have h2 : IsClosed (⋃ m' ∈ A \ {m}, {u | p u = m' u}) :=
    (hA.subset sdiff_subset).isClosed_biUnion fun l _ ↦ isClosed_eq hp l.continuous
  have h3 : ∀ u ∈ S, p u ≠ m u → u ∈ ⋃ m' ∈ A \ {m}, {u | p u = m' u} := by
    intro u hu hne
    obtain ⟨m', hm', hu'⟩ := h u hu
    exact mem_biUnion ⟨hm', fun h ↦ hne (by rw [hu', mem_singleton_iff.1 h])⟩ hu'
  obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_closed_iff.1 hS _ _ h1 h2
    (fun u hu ↦ (em (p u = m u)).imp id (h3 u hu)) ⟨u₀, hu₀, hm0⟩ ⟨u₁, hu₁, h3 u₁ hu₁ hne⟩
  simp only [mem_iUnion] at hu2
  obtain ⟨m', hm', hu2⟩ := hu2
  exact hd m hm m' hm'.1 (fun h ↦ hm'.2 h.symm) u hu (hu1.symm.trans hu2)

/-! ## The first maximum above the chord -/

/-- A continuous function with `G 0 = G 1 = 0` that is positive somewhere on `[0, 1]` has a first
maximum, and it lies inside the interval. -/
lemma exists_first_max {G : ℝ → ℝ} (hG : Continuous G) (h0 : G 0 = 0) (h1 : G 1 = 0) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hGb : 0 < G b) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, 0 < G t₀ ∧ (∀ t ∈ Icc (0 : ℝ) 1, G t ≤ G t₀) ∧
      ∀ t ∈ Ico 0 t₀, G t < G t₀ := by
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨b, hb⟩ hG.continuousOn
  have hM : 0 < G t₁ := hGb.trans_le (hmax hb)
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ {t | G t = G t₁}) :=
    isCompact_Icc.inter_right (isClosed_eq hG continuous_const)
  obtain ⟨t₀, ⟨ht₀, hGt⟩, hleast⟩ := hT.exists_isLeast ⟨t₁, ht₁, rfl⟩
  change G t₀ = G t₁ at hGt
  refine ⟨t₀, ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩, by rwa [hGt], ?_, ?_⟩
  · rintro rfl; rw [h0] at hGt; exact hM.ne hGt
  · rintro rfl; rw [h1] at hGt; exact hM.ne hGt
  · intro t ht; rw [hGt]; exact hmax ht
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    refine lt_of_le_of_ne (by rw [hGt]; exact hmax ht') fun h ↦ ?_
    exact absurd (hleast ⟨ht', h.trans hGt⟩) (not_le.2 ht.2)

/-- **Reentrant points exist.** On every star-like polytope `K = -K` that is not convex there is a
boundary point `v` near which the gauge is the minimum of two different linear functionals with
value `1` at `v`. -/
theorem exists_reentrant_point {K : Set (Fin d → ℝ)} (hK : IsStarLike K) (hP : IsPolytope K)
    (hconv : ¬ Convex ℝ K) :
    ∃ v ∈ frontier K, ∃ l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ, l₁ ≠ l₂ ∧ l₁ v = 1 ∧ l₂ v = 1 ∧
      ∀ᶠ x in 𝓝 v, gauge K x = min (l₁ x) (l₂ x) := by
  have hne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hconv (h ▸ convex_empty)
  have hpc := hK.continuous_gauge hne
  obtain ⟨L, hL, hsel⟩ := exists_selection hK hne hP
  set p := gauge K with hp
  -- the differences of the functionals
  set D : Set ((Fin d → ℝ) →L[ℝ] ℝ) := (image2 (fun l l' ↦ l - l') L L) \ {0} with hD
  have hDf : D.Finite := (hL.image2 _ hL).subset sdiff_subset
  have hD0 : ∀ f ∈ D, f ≠ 0 := fun f hf ↦ hf.2
  have hDm : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → l - l' ∈ D := fun l hl l' hl' h ↦
    ⟨mem_image2_of_mem hl hl', sub_ne_zero.2 h⟩
  -- a generic segment on which the gauge is not convex
  obtain ⟨b, hb, x, y, hxy, hx, hy⟩ : ∃ b ∈ Icc (0 : ℝ) 1, ∃ x y,
      (1 - b) * p x + b * p y < p ((1 - b) • x + b • y) ∧ (∀ f ∈ D, f x ≠ 0) ∧
      ∀ f ∈ D, ∀ g ∈ D, f x • g - g x • f ≠ 0 → (f x • g - g x • f) y ≠ 0 := by
    simp only [Convex, StarConvex, not_forall] at hconv
    obtain ⟨x₀, hx₀, y₀, hy₀, a, b, ha, hb, hab, hnot⟩ := hconv
    obtain rfl : a = 1 - b := by linarith
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    have h0 : (1 - b) * p x₀ + b * p y₀ < p ((1 - b) • x₀ + b • y₀) := by
      have h1 := (hK.gauge_le_one_iff hne).2 hx₀
      have h2 := (hK.gauge_le_one_iff hne).2 hy₀
      have h3 : 1 < p ((1 - b) • x₀ + b • y₀) :=
        not_le.1 fun h ↦ hnot ((hK.gauge_le_one_iff hne).1 h)
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    obtain ⟨x, hx, hxD⟩ := exists_generic
      (O := {x | (1 - b) * p x + b * p y₀ < p ((1 - b) • x + b • y₀)})
      (isOpen_lt (by fun_prop) (by fun_prop)) ⟨x₀, h0⟩ hDf hD0
    obtain ⟨y, hy, hyD⟩ := exists_generic
      (O := {y | (1 - b) * p x + b * p y < p ((1 - b) • x + b • y)})
      (isOpen_lt (by fun_prop) (by fun_prop)) ⟨y₀, hx⟩
      (D := (image2 (fun f g ↦ f x • g - g x • f) D D) \ {0})
      ((hDf.image2 _ hDf).subset sdiff_subset) (fun f hf ↦ hf.2)
    exact ⟨x, y, hy, hxD, fun f hf g hg h ↦ hyD _ ⟨mem_image2_of_mem hf hg, h⟩⟩
  set z : ℝ → (Fin d → ℝ) := fun t ↦ (1 - t) • x + t • y with hz
  have hzc : Continuous z := by fun_prop
  have hlz : ∀ (l : (Fin d → ℝ) →L[ℝ] ℝ) t, l (z t) = (1 - t) * l x + t * l y := by
    intro l t; simp [hz]
  set G : ℝ → ℝ := fun t ↦ p (z t) - ((1 - t) * p x + t * p y) with hG
  obtain ⟨t₀, ht₀, hGpos, hGmax, hGlt⟩ := exists_first_max (G := G) (by fun_prop)
    (by simp [hG, hz]) (by simp [hG, hz]) hb (by simp only [hG]; linarith)
  have hpz : 0 < p (z t₀) := by
    have h1 := mul_nonneg (sub_nonneg.2 ht₀.2.le) (gauge_nonneg (s := K) x)
    have h2 := mul_nonneg ht₀.1.le (gauge_nonneg (s := K) y)
    simp only [hG] at hGpos
    linarith
  -- the functionals that are active at `z t₀`
  set A : Set ((Fin d → ℝ) →L[ℝ] ℝ) := {l ∈ L | l (z t₀) = p (z t₀)} with hA
  have hAf : A.Finite := hL.subset (sep_subset _ _)
  have hloc : ∀ᶠ u in 𝓝 (z t₀), ∃ m ∈ A, p u = m u := by
    have h1 : ∀ᶠ u in 𝓝 (z t₀), ∀ l ∈ L, l (z t₀) ≠ p (z t₀) → l u ≠ p u := by
      rw [eventually_all_finite hL]
      intro l _
      by_cases h : l (z t₀) = p (z t₀)
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · filter_upwards [(isOpen_ne_fun l.continuous hpc).mem_nhds h] with u hu _ using hu
    filter_upwards [h1] with u hu
    obtain ⟨l, hl, hlu⟩ := hsel u
    exact ⟨l, ⟨hl, by_contra fun h ↦ hu l hl h hlu.symm⟩, hlu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hloc
  -- a small step in both directions
  obtain ⟨h, hh0, hhl, hhr, hzl, hzr⟩ : ∃ h : ℝ, 0 < h ∧ t₀ - h ∈ Icc (0 : ℝ) 1 ∧
      t₀ + h ∈ Icc (0 : ℝ) 1 ∧ z (t₀ - h) ∈ Metric.ball (z t₀) ε ∧
      z (t₀ + h) ∈ Metric.ball (z t₀) ε := by
    have hU : (Icc (0 : ℝ) 1 ∩ z ⁻¹' Metric.ball (z t₀) ε) ∈ 𝓝 t₀ :=
      inter_mem (Icc_mem_nhds ht₀.1 ht₀.2)
        (hzc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
    have hl : Tendsto (fun h : ℝ ↦ t₀ - h) (𝓝[>] 0) (𝓝 t₀) :=
      (Continuous.tendsto' (by fun_prop) _ _ (sub_zero _)).mono_left inf_le_left
    have hr : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝[>] 0) (𝓝 t₀) :=
      (Continuous.tendsto' (by fun_prop) _ _ (add_zero _)).mono_left inf_le_left
    obtain ⟨h, ⟨h1, h2⟩, h3⟩ := ((hl.eventually hU).and (hr.eventually hU) |>.and
      self_mem_nhdsWithin).exists
    exact ⟨h, h3, h1.1, h2.1, h1.2, h2.2⟩
  have hGl := hGlt (t₀ - h) ⟨hhl.1, by linarith⟩
  have hGr := hGmax (t₀ + h) hhr
  simp only [hG] at hGl hGr
  by_cases hsub : ∀ l ∈ A, ∀ l' ∈ A, l = l'
  · -- a single active functional is impossible
    exfalso
    obtain ⟨m, hm, hm1⟩ := hball _ hzl
    obtain ⟨m', hm', hm2⟩ := hball _ hzr
    obtain rfl := hsub m hm m' hm'
    have hm0 := hm.2
    rw [hm1, hlz] at hGl
    rw [hm2, hlz] at hGr
    rw [← hm0, hlz] at hGl hGr
    linarith
  -- a difference `f` of two active functionals that is negative at `x`
  obtain ⟨f, hfD, hfz, hfx⟩ : ∃ f ∈ D, f (z t₀) = 0 ∧ f x < 0 := by
    push Not at hsub
    obtain ⟨l, hl, l', hl', hll⟩ := hsub
    have h1 := hDm l hl.1 l' hl'.1 hll
    have h2 := hDm l' hl'.1 l hl.1 hll.symm
    rcases lt_or_gt_of_ne (hx _ h1) with h3 | h3
    · exact ⟨_, h1, by simp [hl.2, hl'.2], h3⟩
    · refine ⟨_, h2, by simp [hl.2, hl'.2], ?_⟩
      simp only [sub_apply] at h3 ⊢
      linarith
  -- all differences of active functionals are multiples of `f`
  have hmul : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → ∀ u, f x * (m u - m' u) = (m x - m' x) * f u := by
    intro m hm m' hm' hmm u
    have hgD := hDm m hm.1 m' hm'.1 hmm
    have hg0 : (m - m') (z t₀) = 0 := by simp [hm.2, hm'.2]
    have h1 : f x • (m - m') - (m - m') x • f = 0 := by
      by_contra hF
      refine hy f hfD _ hgD hF ?_
      rw [hlz] at hfz hg0
      simp only [sub_apply, smul_apply,
        smul_eq_mul] at hg0 ⊢
      have : t₀ * (f x * (m y - m' y) - (m x - m' x) * f y) = 0 := by
        linear_combination f x * hg0 - (m x - m' x) * hfz
      exact (mul_eq_zero.1 this).resolve_left ht₀.1.ne'
    have h2 := congrArg (fun g : (Fin d → ℝ) →L[ℝ] ℝ ↦ g u) h1
    simp only [sub_apply, smul_apply, smul_eq_mul,
      zero_apply] at h2
    linarith
  have hdist : ∀ m ∈ A, ∀ m' ∈ A, m ≠ m' → ∀ u, f u ≠ 0 → m u ≠ m' u := by
    intro m hm m' hm' hmm u hu heq
    have h1 := hmul m hm m' hm' hmm u
    rw [heq, sub_self, mul_zero] at h1
    have h2 : m x - m' x ≠ 0 := hx _ (hDm m hm.1 m' hm'.1 hmm)
    exact mul_ne_zero h2 hu h1.symm
  have hft : ∀ t, t₀ * f (z t) = f x * (t₀ - t) := by
    intro t
    rw [hlz] at hfz ⊢
    linear_combination t * hfz
  have hfl : f (z (t₀ - h)) < 0 := by
    have h1 := hft (t₀ - h)
    rw [sub_sub_cancel] at h1
    by_contra hcon
    linarith [mul_nonneg ht₀.1.le (not_lt.1 hcon), mul_neg_of_neg_of_pos hfx hh0]
  have hfr : 0 < f (z (t₀ + h)) := by
    have h1 := hft (t₀ + h)
    rw [sub_add_cancel_left] at h1
    by_contra hcon
    linarith [mul_nonpos_of_nonneg_of_nonpos ht₀.1.le (not_lt.1 hcon),
      mul_neg_of_neg_of_pos hfx hh0]
  -- the gauge is linear on each side of `f = 0`
  obtain ⟨m₁, hm₁, hS₁⟩ := selection_eq_on (S := Metric.ball (z t₀) ε ∩ {u | f u < 0})
    ((convex_ball _ _).inter (convex_halfSpace_lt f.isBoundedLinearMap.toIsLinearMap
      0)).isPreconnected ⟨_, hzl, hfl⟩ hAf hpc (fun u hu ↦ hball u hu.1)
    (fun m hm m' hm' hmm u hu ↦ hdist m hm m' hm' hmm u (ne_of_lt hu.2))
  obtain ⟨m₂, hm₂, hS₂⟩ := selection_eq_on (S := Metric.ball (z t₀) ε ∩ {u | 0 < f u})
    ((convex_ball _ _).inter (convex_halfSpace_gt f.isBoundedLinearMap.toIsLinearMap
      0)).isPreconnected ⟨_, hzr, hfr⟩ hAf hpc (fun u hu ↦ hball u hu.1)
    (fun m hm m' hm' hmm u hu ↦ hdist m hm m' hm' hmm u (ne_of_gt hu.2))
  -- concavity at `t₀`
  have hgr : m₂ (z (t₀ + h)) < m₁ (z (t₀ + h)) := by
    rw [hS₁ _ ⟨hzl, hfl⟩] at hGl
    rw [hS₂ _ ⟨hzr, hfr⟩] at hGr
    have h0 := hm₁.2
    rw [hlz] at hGl h0
    rw [← h0] at hGl hGr
    rw [hlz m₁]
    linarith
  have hm12 : m₁ ≠ m₂ := by rintro rfl; exact lt_irrefl _ hgr
  have hgx : m₁ x - m₂ x < 0 := by
    have h1 := hmul m₁ hm₁ m₂ hm₂ hm12 (z (t₀ + h))
    by_contra hcon
    linarith [mul_nonneg (not_lt.1 hcon) hfr.le, mul_neg_of_neg_of_pos hfx (sub_pos.2 hgr)]
  have hmin : ∀ u ∈ Metric.ball (z t₀) ε, p u = min (m₁ u) (m₂ u) := by
    intro u hu
    have h1 := hmul m₁ hm₁ m₂ hm₂ hm12 u
    rcases lt_trichotomy (f u) 0 with hfu | hfu | hfu
    · rw [hS₁ u ⟨hu, hfu⟩, min_eq_left]
      by_contra hcon
      linarith [mul_neg_of_neg_of_pos hfx (sub_pos.2 (not_le.1 hcon)),
        mul_pos_of_neg_of_neg hgx hfu]
    · have heq : ∀ m ∈ A, ∀ m' ∈ A, m u = m' u := by
        intro m hm m' hm'
        by_cases hmm : m = m'
        · rw [hmm]
        have h2 := hmul m hm m' hm' hmm u
        rw [hfu, mul_zero] at h2
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hfx.ne)
      obtain ⟨m, hm, hmu⟩ := hball u hu
      rw [hmu, ← heq m hm m₁ hm₁, ← heq m hm m₂ hm₂, min_self]
    · rw [hS₂ u ⟨hu, hfu⟩, min_eq_right]
      by_contra hcon
      linarith [mul_pos_of_neg_of_neg hfx (sub_neg.2 (not_le.1 hcon)),
        mul_neg_of_neg_of_pos hgx hfu]
  -- rescale to the boundary
  have hz0 : z t₀ ≠ 0 := by
    intro h0
    rw [h0, hp, gauge_zero] at hpz
    exact lt_irrefl _ hpz
  refine ⟨(p (z t₀))⁻¹ • z t₀, hK.inv_smul_mem_frontier hne hz0, m₁, m₂, hm12, ?_, ?_, ?_⟩
  · rw [map_smul, hm₁.2, smul_eq_mul, inv_mul_cancel₀ hpz.ne']
  · rw [map_smul, hm₂.2, smul_eq_mul, inv_mul_cancel₀ hpz.ne']
  · have ht : Tendsto (fun u : Fin d → ℝ ↦ p (z t₀) • u) (𝓝 ((p (z t₀))⁻¹ • z t₀))
        (𝓝 (z t₀)) :=
      Continuous.tendsto' (continuous_const_smul _) _ _
        (by rw [smul_smul, mul_inv_cancel₀ hpz.ne', one_smul])
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hε)] with u hu
    have h1 := hmin _ hu
    rw [hp, gauge_smul_nonneg hpz.le, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_min_of_nonneg _ _ hpz.le] at h1
    exact mul_left_cancel₀ hpz.ne' h1

end KrooNonconvexPolytopes
