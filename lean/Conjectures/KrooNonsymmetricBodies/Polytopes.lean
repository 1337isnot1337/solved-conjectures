import Conjectures.CyrusianKaplanPolyhedronVertices
import Conjectures.KrooNonsymmetricBodies.Corner
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Polytopes

Section 3 of the written proof: Proposition 4 and Theorem 2. A convex polytope is the convex hull of
a finite set. Its gauge is the maximum of finitely many linear functionals, namely the extreme
points of the polar body, and has a kink at every point of a face of codimension at least two.
-/

open Filter Topology Set

namespace KrooNonsymmetricBodies

variable {d : ℕ}

/-! ## The gauge of a polytope -/

/-- The gauge is attained by a linear functional that is at most one on `K`. -/
lemma exists_functional_eq_gauge {K : Set (Fin d → ℝ)} (hc : Convex ℝ K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) (x : Fin d → ℝ) :
    ∃ l : (Fin d → ℝ) →L[ℝ] ℝ, l x = gauge K x ∧ ∀ y, l y ≤ gauge K y := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, fun y ↦ by simpa using gauge_nonneg y⟩
  obtain ⟨g, hg, hle⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton x (gauge K x) hx) (gauge K)
    (fun c hc y ↦ by rw [gauge_smul_of_nonneg hc.le, smul_eq_mul])
    (gauge_add_le hc habs) (by
      rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [RingHom.id_apply, smul_eq_mul]
      rcases le_total 0 c with h | h
      · rw [gauge_smul_of_nonneg h, smul_eq_mul]
      · exact (mul_nonpos_of_nonpos_of_nonneg h (gauge_nonneg _)).trans (gauge_nonneg _))
  refine ⟨g.toContinuousLinearMap, ?_, hle⟩
  have := hg ⟨x, Submodule.mem_span_singleton_self x⟩
  rwa [LinearPMap.mkSpanSingleton_apply] at this

/-- The gauge of a convex polytope with the origin in its interior is the maximum of finitely many
linear functionals. -/
theorem exists_finset_gauge {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s)) :
    ∃ J : Finset ((Fin d → ℝ) →L[ℝ] ℝ), (∀ x, ∀ l ∈ J, l x ≤ gauge (convexHull ℝ s) x) ∧
      ∀ x, ∃ l ∈ J, l x = gauge (convexHull ℝ s) x := by
  set K := convexHull ℝ s with hK
  have : Finite s := hs
  let ev : s → ((Fin d → ℝ) →L[ℝ] ℝ) →ᵃ[ℝ] ℝ := fun y ↦
    (ContinuousLinearMap.apply ℝ ℝ (y : Fin d → ℝ)).toLinearMap.toAffineMap
  have hev : ∀ y, Continuous (ev y) := fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (y : Fin d → ℝ)).cont
  set A := CyrusianKaplan.finiteAffinePolyhedron ev fun _ ↦ 1 with hA
  have hfin : (A.extremePoints ℝ).Finite :=
    CyrusianKaplan.finite_extremePoints_finiteAffinePolyhedron ev _ hev
  have hmem : ∀ l, l ∈ A ↔ ∀ x, l x ≤ gauge K x := by
    intro l
    constructor
    · intro hl
      refine le_gauge_of_le_one h0 fun x hx ↦ ?_
      exact convexHull_min (fun y hy ↦ hl ⟨y, hy⟩) (convex_halfSpace_le l.isLinear 1) hx
    · intro hl y
      exact (hl y).trans (gauge_le_one_of_mem (subset_convexHull ℝ s y.2))
  have hclosed : IsClosed A := by
    have : A = ⋂ y, {l | ev y l ≤ 1} := by
      ext l; simp [hA, CyrusianKaplan.finiteAffinePolyhedron]
    rw [this]
    exact isClosed_iInter fun y ↦ isClosed_le (hev y) continuous_const
  have hbdd : Bornology.IsBounded A := by
    obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_ball.mem_iff.1 (mem_interior_iff_mem_nhds.1 h0)
    refine isBounded_iff_forall_norm_le.2 ⟨r⁻¹, fun l hl ↦ ?_⟩
    have h1 : ∀ x, l x ≤ r⁻¹ * ‖x‖ := fun x ↦ by
      rw [le_inv_mul_iff₀ hr0]
      exact (mul_le_mul_of_nonneg_left ((hmem l).1 hl x) hr0.le).trans (mul_gauge_le_norm hr)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ abs_le.2 ⟨?_, h1 x⟩
    have := h1 (-x)
    rw [map_neg, norm_neg] at this
    linarith
  have hcomp : IsCompact A := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  refine ⟨hfin.toFinset, fun x l hl ↦ ?_, fun x ↦ ?_⟩
  · exact (hmem l).1 (hfin.mem_toFinset.1 hl).1 x
  · set M := {l ∈ A | l x = gauge K x} with hM
    have hMc : IsCompact M := hcomp.inter_right
      (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ x).cont continuous_const)
    have hMne : M.Nonempty := by
      obtain ⟨l, h1, h2⟩ := exists_functional_eq_gauge (convex_convexHull ℝ s) h0 x
      exact ⟨l, (hmem l).2 h2, h1⟩
    have hMe : IsExtreme ℝ A M := by
      refine ⟨fun l hl ↦ hl.1, ?_⟩
      rintro l₁ h1 l₂ h2 l ⟨hl, hlx⟩ ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨h1, ?_⟩
      have h3 := (hmem _).1 h1 x
      have h4 := (hmem _).1 h2 x
      simp only [add_apply, smul_apply,
        smul_eq_mul] at hlx
      have h5 : a * (gauge K x - l₁ x) + b * (gauge K x - l₂ x) = 0 := by
        linear_combination -hlx + gauge K x * hab
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 h3), mul_nonneg hb.le (sub_nonneg.2 h4)]
    obtain ⟨l, hl⟩ := hMc.extremePoints_nonempty hMne
    exact ⟨l, hfin.mem_toFinset.2 (hMe.extremePoints_subset_extremePoints hl), hl.1.2⟩

/-- On every line through a boundary point the gauge of a polytope is linear on both sides of the
point, with slopes given by the largest and the smallest value of the active functionals. -/
lemma exists_two_functionals {K : Set (Fin d → ℝ)} {J : Finset ((Fin d → ℝ) →L[ℝ] ℝ)}
    (hJ : ∀ x, ∀ l ∈ J, l x ≤ gauge K x) (hJ' : ∀ x, ∃ l ∈ J, l x = gauge K x)
    {v : Fin d → ℝ} (hv : gauge K v = 1) (w : Fin d → ℝ) :
    ∃ l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ, l₁ v = 1 ∧ l₂ v = 1 ∧
      (∀ l ∈ J, l v = 1 → l₁ w ≤ l w ∧ l w ≤ l₂ w) ∧ ∃ τ : ℝ, 0 < τ ∧
      (∀ t, -τ ≤ t → t ≤ 0 → gauge K (v + t • w) = l₁ (v + t • w)) ∧
      (∀ t, 0 ≤ t → t ≤ τ → gauge K (v + t • w) = l₂ (v + t • w)) := by
  classical
  set A := J.filter fun l ↦ l v = 1 with hA
  have hAne : A.Nonempty := by
    obtain ⟨l, hl, hlv⟩ := hJ' v
    exact ⟨l, Finset.mem_filter.2 ⟨hl, hlv.trans hv⟩⟩
  obtain ⟨l₁, hl₁, hmin⟩ := A.exists_min_image (fun l ↦ l w) hAne
  obtain ⟨l₂, hl₂, hmax⟩ := A.exists_max_image (fun l ↦ l w) hAne
  obtain ⟨hl₁J, h1⟩ := Finset.mem_filter.1 hl₁
  obtain ⟨hl₂J, h2⟩ := Finset.mem_filter.1 hl₂
  refine ⟨l₁, l₂, h1, h2, fun l hl hlv ↦ ⟨hmin l (Finset.mem_filter.2 ⟨hl, hlv⟩),
    hmax l (Finset.mem_filter.2 ⟨hl, hlv⟩)⟩, ?_⟩
  have key : ∀ m : (Fin d → ℝ) →L[ℝ] ℝ, m v = 1 → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ J, l v ≠ 1 →
      l (v + t • w) ≤ m (v + t • w) := by
    intro m hm
    refine (Finset.eventually_all J).2 fun l hl ↦ ?_
    by_cases hlv : l v = 1
    · exact Eventually.of_forall fun t h ↦ absurd hlv h
    have hlt : l v < 1 := lt_of_le_of_ne (hv ▸ hJ v l hl) hlv
    have c1 : ContinuousAt (fun t : ℝ ↦ l (v + t • w)) 0 := by fun_prop
    have c2 : ContinuousAt (fun t : ℝ ↦ m (v + t • w)) 0 := by fun_prop
    filter_upwards [c1.eventually_lt c2 (by simpa [hm] using hlt)] with t ht _ using ht.le
  obtain ⟨τ, hτ, hball⟩ := Metric.eventually_nhds_iff.1 ((key l₁ h1).and (key l₂ h2))
  refine ⟨τ / 2, by positivity, fun t ht ht0 ↦ ?_, fun t ht0 ht ↦ ?_⟩
  · obtain ⟨l, hl, hle⟩ := hJ' (v + t • w)
    refine le_antisymm (hle ▸ ?_) (hJ _ _ hl₁J)
    by_cases hlv : l v = 1
    · have := hmin l (Finset.mem_filter.2 ⟨hl, hlv⟩)
      simp only [map_add, map_smul, smul_eq_mul, hlv, h1]
      nlinarith
    · refine (hball ?_).1 l hl hlv
      rw [Real.dist_eq, sub_zero, abs_of_nonpos ht0]; linarith
  · obtain ⟨l, hl, hle⟩ := hJ' (v + t • w)
    refine le_antisymm (hle ▸ ?_) (hJ _ _ hl₂J)
    by_cases hlv : l v = 1
    · have := hmax l (Finset.mem_filter.2 ⟨hl, hlv⟩)
      simp only [map_add, map_smul, smul_eq_mul, hlv, h2]
      nlinarith
    · refine (hball ?_).2 l hl hlv
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith

/-! ## Proposition 4 and Theorem 2 -/

/-- A stronger form of Proposition 4. Let `K` be a convex polytope with the origin in its interior,
and let `v` be a point of a face `F` of dimension at most `d - 2` with `-v ∉ K`. Then every limit of
sums `h k + g k` along degrees that tend to infinity vanishes at `-v / p (-v)`, where `p` is the
gauge of `K`. For the set `F` only the extremality is needed, not the convexity. -/
theorem limit_eq_zero_of_mem_face {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s)) {F : Set (Fin d → ℝ)}
    (hF : IsExtreme ℝ (convexHull ℝ s) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 2 ≤ d) {v : Fin d → ℝ} (hvF : v ∈ F)
    (hv : -v ∉ convexHull ℝ s) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {f : (Fin d → ℝ) → ℝ} (hf : IsPairLimit (frontier (convexHull ℝ s)) N f) :
    f ((gauge (convexHull ℝ s) (-v))⁻¹ • -v) = 0 := by
  set K := convexHull ℝ s with hKdef
  have hc : Convex ℝ K := convex_convexHull ℝ s
  have hK : IsCompact K := hs.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨J, hJ, hJ'⟩ := exists_finset_gauge hs h0
  -- a direction in the kernel of a functional that is not parallel to `F`
  have hker : ∀ l : (Fin d → ℝ) →L[ℝ] ℝ, ∃ w, l w = 0 ∧ w ∉ vectorSpan ℝ F := by
    intro l
    by_contra! hcon
    have h1 : l.toLinearMap.ker ≤ vectorSpan ℝ F := fun w hw ↦ hcon w hw
    have h2 := Submodule.finrank_mono h1
    have h3 := l.toLinearMap.finrank_range_add_finrank_ker
    have h4 := Submodule.finrank_le l.toLinearMap.range
    rw [Module.finrank_fin_fun] at h3
    rw [Module.finrank_self] at h4
    omega
  have hmove : ∀ w : Fin d → ℝ, w ∉ vectorSpan ℝ F → ∀ τ : ℝ, 0 < τ → v + τ • w ∈ K →
      v + (-τ) • w ∈ K → False := by
    intro w hw τ hτ h1 h2
    have h3 : v ∈ openSegment ℝ (v + τ • w) (v + (-τ) • w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have h4 := vsub_mem_vectorSpan ℝ (hF.left_mem_of_mem_openSegment h1 h2 hvF h3) hvF
    rw [vsub_eq_sub, add_sub_cancel_left] at h4
    exact hw ((Submodule.smul_mem_iff _ hτ.ne').1 h4)
  have hle : ∀ x, gauge K x ≤ 1 → x ∈ K := fun x hx ↦ by
    by_contra h
    exact absurd ((one_lt_gauge_iff hc hK h0).2 h) (not_lt.2 hx)
  have hvK : v ∈ K := hF.subset hvF
  have hv1 : gauge K v = 1 := by
    refine le_antisymm (gauge_le_one_of_mem hvK) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨w, -, hw⟩ := hker 0
    have hx : ∀ u : Fin d → ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), gauge K (v + t • u) < 1 := fun u ↦ by
      have h1 : Continuous fun t : ℝ ↦ gauge K (v + t • u) :=
        (continuous_gauge hc (mem_interior_iff_mem_nhds.1 h0)).comp (by fun_prop)
      exact h1.continuousAt.eventually_lt_const (by simpa using hlt)
    obtain ⟨τ, ⟨h1, h2⟩, hτ⟩ := (((hx w).and (hx (-w))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    exact hmove w hw τ hτ (hle _ h1.le) (hle _ (by simpa using h2.le))
  -- the active functionals do not all agree
  obtain ⟨l, hlJ, hl⟩ := hJ' v
  obtain ⟨w, hlw, hw⟩ := hker l
  obtain ⟨l₁, l₂, h1, h2, hact, τ, hτ, hneg, hpos⟩ := exists_two_functionals hJ hJ' hv1 w
  obtain ⟨hw1, hw2⟩ := hact l hlJ (hl.trans hv1)
  rw [hlw] at hw1 hw2
  have hκ : l₁ w < l₂ w := by
    by_contra! hcon
    refine hmove w hw τ hτ (hle _ ?_) (hle _ ?_)
    · rw [hpos τ hτ.le le_rfl, map_add, map_smul, h2, show l₂ w = 0 by linarith]; simp
    · rw [hneg (-τ) le_rfl (by linarith), map_add, map_smul, h1, show l₁ w = 0 by linarith]; simp
  exact limit_eq_zero_of_kink hc hK h0 hv h1 h2 hκ hτ hneg hpos hN hf

/-- Proposition 4: let `v` be a point in the relative interior of a face `F` of dimension `d - 2` of
a convex polytope `K` with the origin in its interior, and let `-v ∉ K`. Then every limit of sums
`h k + g k` along degrees that tend to infinity vanishes at `-v / p (-v)`. -/
theorem proposition_four {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s)) {F : Set (Fin d → ℝ)}
    (hF : IsExtreme ℝ (convexHull ℝ s) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 2 = d) {v : Fin d → ℝ}
    (hvF : v ∈ intrinsicInterior ℝ F) (hv : -v ∉ convexHull ℝ s) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {f : (Fin d → ℝ) → ℝ}
    (hf : IsPairLimit (frontier (convexHull ℝ s)) N f) :
    f ((gauge (convexHull ℝ s) (-v))⁻¹ • -v) = 0 :=
  limit_eq_zero_of_mem_face hs h0 hF hdim.le (intrinsicInterior_subset hvF) hv hN hf

/-- A convex polytope that is not symmetric has a vertex `v` with `-v ∉ K`. -/
lemma exists_vertex_neg_notMem {s : Set (Fin d → ℝ)} (hs : s.Finite)
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) :
    ∃ v ∈ (convexHull ℝ s).extremePoints ℝ, -v ∉ convexHull ℝ s := by
  set K := convexHull ℝ s with hKdef
  have hc : Convex ℝ K := convex_convexHull ℝ s
  have hK : IsCompact K := hs.isCompact_convexHull (𝕜 := ℝ)
  by_contra! hcon
  have h1 : K ⊆ -K := by
    rw [← closure_convexHull_extremePoints hK hc]
    refine closure_minimal (convexHull_min (fun v hv ↦ ?_) ?_) ?_
    all_goals rw [closure_convexHull_extremePoints hK hc]
    · exact hcon v hv
    · exact hc.neg
    · exact hK.isClosed.neg
  refine hsymm (Subset.antisymm (fun x hx ↦ ?_) h1)
  simpa using h1 (mem_neg.1 hx)

/-- The boundary of a convex polytope `K ≠ -K` in dimension `d ≥ 2` with the origin in its interior
contains a point at which every limit of sums `h k + g k` along degrees that tend to infinity
vanishes. -/
theorem exists_common_zero {s : Set (Fin d → ℝ)} (hd : 2 ≤ d) (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s))
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) :
    ∃ u ∈ frontier (convexHull ℝ s), ∀ (N : ℕ → ℕ) (f : (Fin d → ℝ) → ℝ),
      Tendsto N atTop atTop → IsPairLimit (frontier (convexHull ℝ s)) N f → f u = 0 := by
  obtain ⟨v, hv, hv'⟩ := exists_vertex_neg_notMem hs hsymm
  have hne : -v ≠ 0 := fun h ↦ hv' (h ▸ interior_subset h0)
  refine ⟨_, inv_gauge_smul_mem_frontier (convex_convexHull ℝ s)
    (hs.isCompact_convexHull (𝕜 := ℝ)) h0 hne, fun N f hN hf ↦ ?_⟩
  exact limit_eq_zero_of_mem_face hs h0 (isExtreme_singleton.2 hv)
    (by rwa [vectorSpan_singleton, finrank_bot, zero_add])
    (mem_singleton v) hv' hN hf

/-- Theorem 2, second part: for a convex polytope `K ≠ -K` in dimension `d ≥ 2` with the origin in
its interior, the constant `1` is not a uniform limit on the boundary of sums of homogeneous
polynomials of degrees `N k` and `N k + 1`, for any sequence `N k → ∞`. -/
theorem polytope_not_isPairLimit_one {s : Set (Fin d → ℝ)} (hd : 2 ≤ d) (hs : s.Finite)
    (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s))
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ¬ IsPairLimit (frontier (convexHull ℝ s)) N fun _ ↦ 1 := by
  intro h
  obtain ⟨u, -, hu⟩ := exists_common_zero hd hs h0 hsymm
  exact one_ne_zero (hu N _ hN h)

/-- Theorem 2, first part: the boundary of a convex polytope `K ≠ -K` in dimension `d ≥ 2` with the
origin in its interior does not have the homogeneous approximation property. -/
theorem polytope_not_hasHomogeneousApproximation {s : Set (Fin d → ℝ)} (hd : 2 ≤ d)
    (hs : s.Finite) (h0 : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ s))
    (hsymm : -convexHull ℝ s ≠ convexHull ℝ s) :
    ¬ HasHomogeneousApproximation (frontier (convexHull ℝ s)) :=
  fun h ↦ polytope_not_isPairLimit_one hd hs h0 hsymm tendsto_id (h _ continuousOn_const)

end KrooNonsymmetricBodies
