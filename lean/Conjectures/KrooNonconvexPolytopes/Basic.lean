import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Exceptional zero sets of star-like sets: definitions and the gauge

The definitions of star-like sets, polytopes that need not be convex, their facets, and Kroó's
exceptional zero set `Z(K)`, followed by the basic facts about the gauge of a star-like set.
-/

open Set Filter Topology Bornology Pointwise

namespace KrooNonconvexPolytopes

/-- A compact set `K = -K` in `ℝ ^ d` is star-like if `t x` is an interior point of `K` for all
`x ∈ K` and `0 ≤ t < 1`. -/
structure IsStarLike {d : ℕ} (K : Set (Fin d → ℝ)) : Prop where
  isCompact : IsCompact K
  neg_eq : -K = K
  smul_mem_interior : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t < 1 → t • x ∈ interior K

/-- A polytope, not necessarily convex: a bounded set that is a finite union of finite
intersections of closed half-spaces `{x | a x ≤ c}`. A bounded finite intersection of closed
half-spaces is the convex hull of a finite set, so these are the finite unions of convex
polytopes. -/
def IsPolytope {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  IsBounded K ∧ ∃ (ι κ : Type) (_ : Finite ι) (_ : Finite κ)
    (a : ι → κ → (Fin d → ℝ) →L[ℝ] ℝ) (c : ι → κ → ℝ), K = ⋃ i, ⋂ j, {x | a i j x ≤ c i j}

/-- The points of the hyperplane `{x | l x = c}` that have a neighbourhood in this hyperplane
which consists of boundary points of `K`. -/
def flatPart {d : ℕ} (K : Set (Fin d → ℝ)) (l : (Fin d → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    Set (Fin d → ℝ) :=
  {x | l x = c ∧ ∀ᶠ y in 𝓝[{y | l y = c}] x, y ∈ frontier K}

/-- A facet of `K`: the closure of a connected component of the flat part of the boundary of `K`
in some hyperplane. -/
def IsFacet {d : ℕ} (K F : Set (Fin d → ℝ)) : Prop :=
  ∃ (l : (Fin d → ℝ) →L[ℝ] ℝ) (c : ℝ) (x : Fin d → ℝ), l ≠ 0 ∧ x ∈ flatPart K l c ∧
    F = closure (connectedComponentIn (flatPart K l c) x)

/-- An inner facet of `K` in the sense of Kroó: a facet that is not contained in the boundary of
the convex hull of `K`. It may touch this boundary. -/
def IsInnerFacet {d : ℕ} (K F : Set (Fin d → ℝ)) : Prop :=
  IsFacet K F ∧ ¬ F ⊆ frontier (convexHull ℝ K)

/-- A facet that lies in the interior of the convex hull of `K`. This is stronger than
`IsInnerFacet`. -/
def IsInteriorFacet {d : ℕ} (K F : Set (Fin d → ℝ)) : Prop :=
  IsFacet K F ∧ F ⊆ interior (convexHull ℝ K)

lemma IsFacet.nonempty {d : ℕ} {K F : Set (Fin d → ℝ)} (h : IsFacet K F) : F.Nonempty := by
  obtain ⟨l, c, x, -, hx, rfl⟩ := h
  exact ⟨x, subset_closure (mem_connectedComponentIn hx)⟩

lemma IsInteriorFacet.isInnerFacet {d : ℕ} {K F : Set (Fin d → ℝ)} (h : IsInteriorFacet K F) :
    IsInnerFacet K F := by
  refine ⟨h.1, fun hF ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.1.nonempty
  exact (hF hx).2 (h.2 hx)

/-- `f` is in `limitFunctions K` if there are real homogeneous polynomials `h n` of degree `n`
and `g n` of degree `n + 1` such that `h n + g n` converges to `f` uniformly on the boundary of
`K`. This is the class `𝒜(K)`; only the values of `f` on the boundary matter. -/
def limitFunctions {d : ℕ} (K : Set (Fin d → ℝ)) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ h g : ℕ → MvPolynomial (Fin d) ℝ,
    (∀ n, (h n).IsHomogeneous n) ∧ (∀ n, (g n).IsHomogeneous (n + 1)) ∧
    TendstoUniformlyOn (fun n x ↦ MvPolynomial.eval x (h n) + MvPolynomial.eval x (g n)) f atTop
      (frontier K)}

/-- The larger class of limits along some sequence of degrees `N k → ∞`. -/
def subseqLimitFunctions {d : ℕ} (K : Set (Fin d → ℝ)) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ (N : ℕ → ℕ) (h g : ℕ → MvPolynomial (Fin d) ℝ), Tendsto N atTop atTop ∧
    (∀ k, (h k).IsHomogeneous (N k)) ∧ (∀ k, (g k).IsHomogeneous (N k + 1)) ∧
    TendstoUniformlyOn (fun k x ↦ MvPolynomial.eval x (h k) + MvPolynomial.eval x (g k)) f atTop
      (frontier K)}

/-- Kroó's exceptional zero set `Z(K)`: the boundary points at which every function in `𝒜(K)`
vanishes. -/
def zeroSet {d : ℕ} (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | x ∈ frontier K ∧ ∀ f ∈ limitFunctions K, f x = 0}

/-- The exceptional zero set of the larger class `subseqLimitFunctions K`. -/
def subseqZeroSet {d : ℕ} (K : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | x ∈ frontier K ∧ ∀ f ∈ subseqLimitFunctions K, f x = 0}

lemma limitFunctions_subset {d : ℕ} (K : Set (Fin d → ℝ)) :
    limitFunctions K ⊆ subseqLimitFunctions K := by
  rintro f ⟨h, g, hh, hg, hf⟩
  exact ⟨id, h, g, tendsto_id, hh, hg, hf⟩

lemma subseqZeroSet_subset {d : ℕ} (K : Set (Fin d → ℝ)) : subseqZeroSet K ⊆ zeroSet K :=
  fun _ hx ↦ ⟨hx.1, fun f hf ↦ hx.2 f (limitFunctions_subset K hf)⟩

/-! ## The gauge of a star-like set -/

section Gauge

variable {d : ℕ} {K : Set (Fin d → ℝ)}

lemma IsStarLike.zero_mem_interior (hK : IsStarLike K) (hne : K.Nonempty) :
    (0 : Fin d → ℝ) ∈ interior K := by
  obtain ⟨x, hx⟩ := hne
  simpa using hK.smul_mem_interior x hx 0 le_rfl one_pos

lemma IsStarLike.mem_nhds_zero (hK : IsStarLike K) (hne : K.Nonempty) :
    K ∈ 𝓝 (0 : Fin d → ℝ) := mem_interior_iff_mem_nhds.1 (hK.zero_mem_interior hne)

lemma IsStarLike.gauge_lt_one_iff (hK : IsStarLike K) (hne : K.Nonempty) {x : Fin d → ℝ} :
    gauge K x < 1 ↔ x ∈ interior K := by
  refine ⟨fun h ↦ ?_, fun h ↦ interior_subset_gauge_lt_one K h⟩
  obtain ⟨r, hr0, hr1, y, hy, rfl⟩ :=
    exists_lt_of_gauge_lt (absorbent_nhds_zero (hK.mem_nhds_zero hne)) h
  exact hK.smul_mem_interior y hy r hr0.le hr1

lemma IsStarLike.gauge_le_one_iff (hK : IsStarLike K) (hne : K.Nonempty) {x : Fin d → ℝ} :
    gauge K x ≤ 1 ↔ x ∈ K := by
  refine ⟨fun h ↦ ?_, gauge_le_one_of_mem⟩
  have h1 : ∀ᶠ r : ℝ in 𝓝[<] 1, r • x ∈ K := by
    filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    apply interior_subset
    rw [← hK.gauge_lt_one_iff hne, gauge_smul_of_nonneg hr.1, smul_eq_mul]
    exact (mul_le_of_le_one_right hr.1 h).trans_lt hr.2
  have h2 : Tendsto (fun r : ℝ ↦ r • x) (𝓝[<] 1) (𝓝 x) :=
    (Continuous.tendsto' (continuous_id.smul continuous_const) _ _
      (one_smul _ _)).mono_left inf_le_left
  exact hK.isCompact.isClosed.mem_of_tendsto h2 h1

/-- The boundary of a star-like set is the unit sphere of its gauge. -/
lemma IsStarLike.mem_frontier_iff (hK : IsStarLike K) (hne : K.Nonempty) {x : Fin d → ℝ} :
    x ∈ frontier K ↔ gauge K x = 1 := by
  rw [hK.isCompact.isClosed.frontier_eq, Set.mem_sdiff, ← hK.gauge_le_one_iff hne,
    ← hK.gauge_lt_one_iff hne, not_lt, ← le_antisymm_iff]

lemma IsStarLike.gauge_pos (hK : IsStarLike K) (hne : K.Nonempty) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < gauge K x :=
  (_root_.gauge_pos (absorbent_nhds_zero (hK.mem_nhds_zero hne))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isCompact.isBounded)).2 hx

lemma gauge_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℝ) :
    gauge K (t • x) = t * gauge K x := by
  rw [gauge_smul_of_nonneg ht, smul_eq_mul]

lemma IsStarLike.inv_smul_mem_frontier (hK : IsStarLike K) (hne : K.Nonempty) {x : Fin d → ℝ}
    (hx : x ≠ 0) : (gauge K x)⁻¹ • x ∈ frontier K := by
  have h := hK.gauge_pos hne hx
  rw [hK.mem_frontier_iff hne, gauge_smul_nonneg (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']

/-- For a star-like set the infimum in the definition of the gauge is a minimum:
`p(x) = min {t ≥ 0 | x ∈ t K}`. -/
theorem IsStarLike.isLeast_gauge (hK : IsStarLike K) (hne : K.Nonempty) (x : Fin d → ℝ) :
    IsLeast {t : ℝ | 0 ≤ t ∧ x ∈ t • K} (gauge K x) := by
  refine ⟨⟨gauge_nonneg x, ?_⟩, fun t ht ↦ gauge_le_of_mem ht.1 ht.2⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [gauge_zero, zero_smul_set hne]
    exact mem_singleton _
  · rw [mem_smul_set_iff_inv_smul_mem₀ (hK.gauge_pos hne hx).ne']
    exact hK.isCompact.isClosed.frontier_subset (hK.inv_smul_mem_frontier hne hx)

/-- The gauge of a star-like set is continuous. -/
lemma IsStarLike.continuous_gauge (hK : IsStarLike K) (hne : K.Nonempty) :
    Continuous (gauge K) := by
  have hlt : ∀ a : ℝ, 0 < a → {x | gauge K x < a} = (fun x ↦ a⁻¹ • x) ⁻¹' interior K := by
    intro a ha
    ext x
    rw [mem_preimage, ← hK.gauge_lt_one_iff hne, gauge_smul_nonneg (inv_nonneg.2 ha.le),
      inv_mul_lt_one₀ ha, mem_ofPred_eq]
  have hgt : ∀ a : ℝ, 0 < a → {x | a < gauge K x} = (fun x ↦ a⁻¹ • x) ⁻¹' Kᶜ := by
    intro a ha
    ext x
    rw [mem_preimage, mem_compl_iff, ← hK.gauge_le_one_iff hne,
      gauge_smul_nonneg (inv_nonneg.2 ha.le), inv_mul_le_one₀ ha, mem_ofPred_eq, not_le]
  rw [OrderTopology.continuous_iff]
  intro a
  constructor
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · convert isOpen_univ
      exact eq_univ_of_forall fun x ↦ ha.trans_le (gauge_nonneg x)
    · have : gauge K ⁻¹' Ioi 0 = {0}ᶜ := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun h h0 ↦ by simp [h0] at h, hK.gauge_pos hne⟩
      rw [this]; exact isOpen_compl_singleton
    · have := hgt a ha
      change IsOpen {x | a < gauge K x}
      rw [this]
      exact hK.isCompact.isClosed.isOpen_compl.preimage (by fun_prop)
  · rcases le_or_gt a 0 with ha | ha
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun x hx ↦ not_lt.2 (ha.trans (gauge_nonneg x)) hx
    · change IsOpen {x | gauge K x < a}
      rw [hlt a ha]
      exact isOpen_interior.preimage (by fun_prop)

/-- The gauge of a star-like set is at most a multiple of the norm. -/
lemma IsStarLike.exists_gauge_le (hK : IsStarLike K) (hne : K.Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, gauge K x ≤ b * ‖x‖ := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hK.mem_nhds_zero hne)
  refine ⟨ε⁻¹, inv_pos.2 hε, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn := norm_pos_iff.2 hx
  apply gauge_le_of_mem (by positivity)
  rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity)]
  apply hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  field_simp
  exact le_rfl

lemma IsStarLike.neg_mem_frontier (hK : IsStarLike K) {x : Fin d → ℝ} (hx : x ∈ frontier K) :
    -x ∈ frontier K := by
  have h : -frontier K = frontier K := by
    have := (Homeomorph.neg (Fin d → ℝ)).preimage_frontier K
    simpa [Set.neg_preimage, hK.neg_eq] using this
  rw [← h]; simpa using hx

end Gauge

/-! ## Homogeneous polynomials -/

lemma sum_exponents {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    {m : Fin d →₀ ℕ} (hm : m ∈ h.support) : ∑ i, m i = n := by
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact hh (MvPolynomial.mem_support_iff.1 hm)

lemma eval_smul_homogeneous {d n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (r : ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval (r • x) h = r ^ n * MvPolynomial.eval x h := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : ∑ i, m i = n := sum_exponents hh hm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hd]
  ring

lemma continuous_eval {d : ℕ} (h : MvPolynomial (Fin d) ℝ) :
    Continuous fun x ↦ MvPolynomial.eval x h := MvPolynomial.continuous_eval h

/-- A bound on the boundary extends to the whole space: `|h| ≤ C p ^ N`. -/
lemma IsStarLike.abs_eval_le {d N : ℕ} {K : Set (Fin d → ℝ)} (hK : IsStarLike K)
    {z : Fin d → ℝ} (hz : z ∈ frontier K) {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous N)
    {C : ℝ} (hC : ∀ x ∈ frontier K, |MvPolynomial.eval x h| ≤ C) (x : Fin d → ℝ) :
    |MvPolynomial.eval x h| ≤ C * gauge K x ^ N := by
  have hne : K.Nonempty := ⟨z, hK.isCompact.isClosed.frontier_subset hz⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 := eval_smul_homogeneous hh 0 z
    rw [zero_smul] at h1
    rw [h1, gauge_zero, abs_mul, abs_pow, abs_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC z hz) (by positivity)
  have hp := hK.gauge_pos hne hx
  have h1 := hC _ (hK.inv_smul_mem_frontier hne hx)
  rw [eval_smul_homogeneous hh, abs_mul, abs_of_pos (pow_pos (inv_pos.2 hp) N), inv_pow,
    inv_mul_le_iff₀ (pow_pos hp N)] at h1
  linarith

end KrooNonconvexPolytopes
