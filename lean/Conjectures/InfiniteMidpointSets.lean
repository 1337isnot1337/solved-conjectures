import Conjectures.InfiniteMidpointSets.Finite
import Conjectures.InfiniteMidpointSets.Points
import Conjectures.InfiniteMidpointSets.SmoothNorm

/-!
# Smooth strictly convex spaces with infinite midpoint sets

An M-set in a real normed space is a set of vectors of norm greater than one such that the midpoint
of any two distinct vectors is a unit vector.  This module proves, without assuming any published
result:

* `exists_smooth_strictConvex_infinite_isMSet`: for every `d ≥ 4` there is a smooth, strictly
  convex, real normed space of dimension `d` with an infinite M-set.  The case `d = 4`, stated
  separately as `swanepoel_conjecture_one`, is Conjecture 1 of K. J. Swanepoel, *Midpoint sets
  contained in the unit sphere of a normed space*.
* `IsMSet.finite` (in `InfiniteMidpointSets.Finite`): if the unit sphere is a `C²` hypersurface
  with positive definite second fundamental form, then every M-set is finite.
* `IsMSet.encard_le_three`: in dimension one an M-set has at most three points.

Swanepoel's bounds for M-sets in strictly convex spaces of dimensions two and three are neither
proved nor used.
-/

namespace InfiniteMidpointSets

open Set Module
open scoped RealInnerProductSpace

section Construction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The construction, as a function `N` on a Euclidean space of dimension at least four. -/
theorem exists_norm_function {v : Fin 4 → V} (hv : Orthonormal ℝ v) :
    ∃ N : V → ℝ, (∀ z, z ≠ 0 → 0 < N z) ∧ (∀ z w, N (z + w) ≤ N z + N w) ∧
      (∀ (r : ℝ) z, N (r • z) = |r| * N z) ∧ (∀ z, z ≠ 0 → DifferentiableAt ℝ N z) ∧
      (∀ z w, N z = 1 → N w = 1 → z ≠ w → N (z + w) < 2) ∧
      ∃ f : ℕ → V, Function.Injective f ∧ (∀ n, 1 < N (f n)) ∧
        ∀ n m, n ≠ m → N ((1 / 2 : ℝ) • (f n + f m)) = 1 := by
  set c : V := curve v 2 with hc
  set e : Idx → V := fun p => pt v p.1.1 + pt v p.1.2 with he
  set L : Idx → V := fun p => func v p.1.1 p.1.2 with hL
  have hec : Continuous e := by
    have := continuous_pt v
    fun_prop
  have hLc : Continuous L := (continuous_func v).comp continuous_subtype_val
  have hgap : ∀ p q, ‖e q - e p‖ ^ 2 ≤ 16 * ⟪L p, e q - e p⟫ := fun p q => gap hv p.2 q.2
  have hpt : ∀ j, ‖pt v j‖ ^ 2 ≤ 1 / 100 := fun j => by
    linarith [norm_pt_sq hv j, σ_le_ρ j, ρ_small j]
  have hen : ∀ p, ‖e p‖ ≤ 1 / 5 := fun p => by
    have h1 : ∀ j, ‖pt v j‖ ≤ 1 / 10 := fun j =>
      le_of_sq_le_sq (by linarith [hpt j]) (by norm_num)
    linarith [norm_add_le (pt v p.1.1) (pt v p.1.2), h1 p.1.1, h1 p.1.2]
  have hcn : ‖c‖ ≤ 10 := by
    have := norm_curve_sq hv 2
    exact le_of_sq_le_sq (by rw [hc, this]; norm_num) (by norm_num)
  have hLc2 : ∀ p, 2 ≤ ⟪L p, c⟫ ∧ ⟪L p, c⟫ ≤ 8 := fun p => by
    simp only [hL, hc, inner_func_curve hv, poly]
    have ha0 := τ_nonneg p.1.1
    have ha1 := τ_le p.1.1
    have hb0 := τ_nonneg p.1.2
    have hb1 := τ_le p.1.2
    have h1 : 2 ≤ (2 - τ p.1.1) ^ 2 - τ p.1.1 ^ 2 / 8 := by nlinarith
    have h2 : (2 - τ p.1.1) ^ 2 - τ p.1.1 ^ 2 / 8 ≤ 4 := by nlinarith
    constructor <;> nlinarith
  have hLe1 : ∀ p q, |⟪L p, e q⟫| ≤ 1 := fun p q => by
    have h1 : ∀ j, |⟪L p, pt v j⟫| ≤ 1 / 2 := fun j => by
      simp only [hL, inner_func_pt hv, poly]
      have ha0 := τ_nonneg p.1.1
      have ha1 := τ_le p.1.1
      have hb0 := τ_nonneg p.1.2
      have hb1 := τ_le p.1.2
      have hj0 := τ_nonneg j
      have hj1 := τ_le j
      have h1 : |τ j - 5 / 4 * τ p.1.2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |(τ j - τ p.1.1) ^ 2 - τ p.1.1 ^ 2 / 8| ≤ 1 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      rw [abs_mul, abs_mul, abs_of_nonneg (ρ_nonneg j)]
      calc _ ≤ (1 / 256 : ℝ) * (1 * 1) := by
            have := ρ_nonneg j
            gcongr
            exact ρ_small j
        _ ≤ _ := by norm_num
    simp only [he, inner_add_right]
    linarith [abs_add_le ⟪L p, pt v q.1.1⟫ ⟪L p, pt v q.1.2⟫, h1 q.1.1, h1 q.1.2]
  -- the points and the normalized functionals
  set A : Idx → ℝ := fun p => ⟪L p, c⟫ - ⟪L p, e p⟫ with hA
  have hA1 : ∀ p, 1 ≤ A p ∧ A p ≤ 9 := fun p => by
    have h1 := hLc2 p
    have h2 := abs_le.1 (hLe1 p p)
    constructor <;> simp only [hA] <;> linarith
  have hAc : Continuous A := by fun_prop
  set x : Idx → V := fun p => e p - c with hx
  set φ : Idx → V := fun p => -(A p)⁻¹ • L p with hφ
  have hφz : ∀ p z, ⟪φ p, z⟫ = -⟪L p, z⟫ / A p := fun p z => by
    simp only [hφ, real_inner_smul_left]
    ring
  have hφx : ∀ p q, ⟪φ p, x q⟫ = 1 - ⟪L p, e q - e p⟫ / A p := fun p q => by
    have : A p ≠ 0 := by linarith [hA1 p]
    rw [hφz, hx, inner_sub_right, inner_sub_right]
    field_simp
    simp only [hA]
    ring
  have hxn : ∀ p, ‖x p‖ ≤ 11 := fun p => by
    linarith [norm_sub_le (e p) c, hen p]
  have hφpos : ∀ p q, 0 < ⟪φ p, x q⟫ := fun p q => by
    rw [hφz]
    have h1 := hA1 p
    refine div_pos ?_ (by linarith)
    rw [hx, inner_sub_right]
    linarith [hLc2 p, abs_le.1 (hLe1 p q)]
  have hinj : ∀ p q, p ≠ q → e p ≠ e q := by
    intro p q hpq h
    obtain ⟨h1, h2⟩ := pair_injective hv p.2 q.2 h
    exact hpq (Subtype.ext (Prod.ext h1 h2))
  obtain ⟨N, hN0, hNadd, hNsmul, hNd, hNs, hNx, hNφ⟩ := exists_smooth_strict (x := x) (φ := φ)
    (μ := 1 / 484) (hec.sub continuous_const) ((hAc.inv₀ fun p => by linarith [hA1 p]).neg.smul hLc)
    (fun p => by simp [hφx]) (by norm_num)
    (fun p q => by
      rw [hφx, hx, norm_sub_rev, sub_sub_sub_cancel_right]
      have h1 := hgap p q
      have h2 := hA1 p
      have h3 : 1 / 484 * ‖e q - e p‖ ^ 2 ≤ ⟪L p, e q - e p⟫ / A p := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg ‖e q - e p‖]
      linarith)
    (fun p q => by
      have h1 : ‖x p + x q‖ ≤ 22 := by linarith [norm_add_le (x p) (x q), hxn p, hxn q]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [hφpos p q])
    (fun p q hpq => by
      refine ⟨fun h => hinj p q hpq (sub_left_injective h), fun h => ?_⟩
      have h1 := hφpos p q
      have h2 := hφpos p p
      rw [h, inner_neg_right] at h2
      linarith)
  refine ⟨N, hN0, hNadd, hNsmul, hNd, hNs, fun n => (2 : ℝ) • pt v n - c, ?_, fun n => ?_,
    fun n m hnm => ?_⟩
  · intro n m h
    by_contra hnm
    refine hinj ⟨(n, ⊤), .inl (ENat.natCast_lt_top n)⟩ ⟨(m, ⊤), .inl (ENat.natCast_lt_top m)⟩
      (fun h => hnm ?_) ?_
    · exact Nat.cast_injective (R := ℕ∞) (congrArg (fun q : Idx => q.1.1) h)
    have h1 : (2 : ℝ) • pt v n = (2 : ℝ) • pt v m := sub_left_injective h
    simpa [he] using smul_right_injective V (two_ne_zero (α := ℝ)) h1
  · set p : Idx := ⟨(n, ⊤), .inl (ENat.natCast_lt_top n)⟩
    refine lt_of_lt_of_le ?_ (hNφ p ((2 : ℝ) • pt v n - c))
    have h1 : (2 : ℝ) • pt v n - c = x p + pt v n := by
      simp only [hx, he, p, pt_top]; module
    have h2 : ⟪L p, pt v n⟫ < 0 := by
      have := poly_left p.2
      simp only [hL, inner_func_pt hv]
      exact this.trans_lt (neg_lt_zero.2 (σ_pos n))
    rw [h1, inner_add_right, hφx, sub_self, inner_zero_right, zero_div, sub_zero, hφz]
    have := div_pos (neg_pos.2 h2) (show 0 < A p by linarith [hA1 p])
    linarith
  · have main : ∀ n m : ℕ, n < m →
        N ((1 / 2 : ℝ) • ((2 : ℝ) • pt v n - c + ((2 : ℝ) • pt v m - c))) = 1 := by
      intro n m h
      refine Eq.trans (congrArg N ?_) (hNx ⟨((n : ℕ∞), (m : ℕ∞)), .inl (Nat.cast_lt.2 h)⟩)
      simp only [hx, he]
      module
    rcases lt_or_gt_of_ne hnm with h | h
    · exact main n m h
    · rw [add_comm]; exact main m n h

end Construction

/-- The vector space `ℝ ^ d` without a preferred norm; it carries the constructed norm. -/
def Carrier (d : ℕ) : Type := Fin d → ℝ

noncomputable instance (d : ℕ) : AddCommGroup (Carrier d) :=
  inferInstanceAs (AddCommGroup (Fin d → ℝ))

noncomputable instance (d : ℕ) : Module ℝ (Carrier d) :=
  inferInstanceAs (Module ℝ (Fin d → ℝ))

/-- The identity from `Carrier d` to Euclidean space. -/
noncomputable def Carrier.toEuclidean (d : ℕ) : Carrier d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm

/-- Theorem 1: for every `d ≥ 4` there is a real normed space of dimension `d` that is smooth and
strictly convex and has an infinite M-set. -/
theorem exists_smooth_strictConvex_infinite_isMSet (d : ℕ) (hd : 4 ≤ d) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      finrank ℝ X = d ∧ IsSmoothSpace X ∧ StrictConvexSpace ℝ X ∧
        ∃ S : Set X, S.Infinite ∧ IsMSet S := by
  have hv : Orthonormal ℝ fun i : Fin 4 =>
      EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hd i) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp _ (Fin.castLE_injective hd)
  obtain ⟨N, hN0, hNadd, hNsmul, hNd, hNs, f, hf, hf1, hfm⟩ := exists_norm_function hv
  set T := Carrier.toEuclidean d
  have hN00 : N 0 = 0 := by simpa using hNsmul 0 0
  have hNnn : ∀ z, 0 ≤ N z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hN00.ge
    · exact (hN0 z hz).le
  let : Norm (Carrier d) := ⟨fun z => N (T z)⟩
  have hnorm : ∀ z : Carrier d, ‖z‖ = N (T z) := fun _ => rfl
  have core : NormedSpace.Core ℝ (Carrier d) :=
    { norm_nonneg := fun z => hNnn _
      norm_smul := fun r z => by rw [hnorm, hnorm, map_smul, hNsmul, Real.norm_eq_abs]
      norm_triangle := fun z w => by rw [hnorm, hnorm, hnorm, map_add]; exact hNadd _ _
      norm_eq_zero_iff := fun z => by
        rw [hnorm]
        refine ⟨fun h => ?_, fun h => by rw [h, map_zero, hN00]⟩
        by_contra hz
        exact (hN0 (T z) (by simpa using hz)).ne' h }
  let i1 : NormedAddCommGroup (Carrier d) := NormedAddCommGroup.ofCore core
  let i2 : NormedSpace ℝ (Carrier d) := NormedSpace.ofCore core
  have hrank : finrank ℝ (Carrier d) = d := by
    rw [T.finrank_eq, finrank_euclideanSpace_fin]
  have : FiniteDimensional ℝ (Carrier d) := T.symm.finiteDimensional
  refine ⟨Carrier d, i1, i2, hrank, fun z hz => ?_, ?_, T.symm '' range f, ?_, ?_, ?_⟩
  · have h1 : DifferentiableAt ℝ T z :=
      (LinearMap.toContinuousLinearMap T.toLinearMap).differentiableAt
    exact (hNd (T z) (by simpa using hz)).comp z h1
  · refine StrictConvexSpace.of_pairwise_sphere_norm_ne_two fun z hz w hw hzw => ?_
    rw [mem_sphere_zero_iff_norm] at hz hw
    refine ne_of_lt ?_
    rw [hnorm, map_add]
    exact hNs _ _ hz hw (T.injective.ne hzw)
  · exact (infinite_range_of_injective hf).image T.symm.injective.injOn
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [hnorm, T.apply_symm_apply]
    exact hf1 n
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ _ ⟨_, ⟨m, rfl⟩, rfl⟩ hnm
    rw [hnorm, map_smul, map_add, T.apply_symm_apply, T.apply_symm_apply]
    exact hfm n m fun h => hnm (by rw [h])

/-- Conjecture 1 of Swanepoel (2011): some smooth, strictly convex, four-dimensional real normed
space has an infinite M-set. -/
theorem swanepoel_conjecture_one :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      finrank ℝ X = 4 ∧ IsSmoothSpace X ∧ StrictConvexSpace ℝ X ∧
        ∃ S : Set X, S.Infinite ∧ IsMSet S :=
  exists_smooth_strictConvex_infinite_isMSet 4 le_rfl

/-- In a one-dimensional real normed space every M-set has at most three points. -/
theorem IsMSet.encard_le_three {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : finrank ℝ X = 1) {S : Set X} (hS : IsMSet S) : S.encard ≤ 3 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hx1 := hS.1 x hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsub : S ⊆ {x, (2 / ‖x‖ - 1) • x, (-(2 / ‖x‖) - 1) • x} := by
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · simp
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hX hx0 y
    have h1 := hS.norm_add hy hx hyx
    rw [show t • x + x = (t + 1) • x by module, norm_smul, Real.norm_eq_abs] at h1
    have h2 : |t + 1| = 2 / ‖x‖ := by rw [eq_div_iff hn.ne', h1]
    rcases (abs_eq (by positivity)).1 h2 with h3 | h3
    · right; left
      rw [← h3, add_sub_cancel_right]
    · right; right
      rw [mem_singleton_iff, ← h3, add_sub_cancel_right]
  refine (encard_le_encard hsub).trans ?_
  refine (encard_insert_le _ _).trans ?_
  calc _ ≤ (1 : ℕ∞) + 1 + 1 := by
        gcongr
        exact (encard_insert_le _ _).trans (by rw [encard_singleton])
    _ = 3 := by norm_num

/-- In a one-dimensional real normed space every M-set has at most two points, which is sharp and
improves `IsMSet.encard_le_three`. -/
theorem IsMSet.encard_le_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : finrank ℝ X = 1) {S : Set X} (hS : IsMSet S) : S.encard ≤ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have h3 : (3 : ℕ∞) ≤ S.encard := by
    simpa [two_add_one_eq_three] using Order.add_one_le_of_lt hcon
  obtain ⟨T, hTS, hT⟩ := exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 hT
  have hx : x ∈ S := hTS (by simp)
  have hy : y ∈ S := hTS (by simp)
  have hz : z ∈ S := hTS (by simp)
  have hx1 := hS.1 x hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx1
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one hX hx0 y
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hX hx0 z
  have h1 := hS.norm_add hx hy hxy
  have h2 := hS.norm_add hx hz hxz
  have h3 := hS.norm_add hy hz hyz
  have hst : s ≠ t := fun h => hyz (by rw [h])
  rw [show x + s • x = (1 + s) • x by module, norm_smul, Real.norm_eq_abs] at h1
  rw [show x + t • x = (1 + t) • x by module, norm_smul, Real.norm_eq_abs] at h2
  rw [← add_smul, norm_smul, Real.norm_eq_abs] at h3
  have hn : ‖x‖ ≠ 0 := by positivity
  have h4 : |1 + s| = |1 + t| := mul_right_cancel₀ hn (h1.trans h2.symm)
  have h5 : |s + t| = |1 + s| := mul_right_cancel₀ hn (h3.trans h1.symm)
  rcases abs_eq_abs.1 h4 with h | h
  · exact hst (by linarith)
  · rw [show s + t = -2 by linarith] at h5
    rw [← h5] at h1
    norm_num at h1
    linarith

/-- The bound two is attained in dimension one: `{3 / 2, -7 / 2}` is an M-set in `ℝ`. -/
theorem isMSet_real_pair : IsMSet ({3 / 2, -7 / 2} : Set ℝ) := by
  constructor
  · rintro x (rfl | rfl) <;> norm_num [abs_of_pos, abs_of_neg]
  · rintro x (rfl | rfl) y (rfl | rfl) h <;> first | exact absurd rfl h | norm_num

/-- For every `d ≥ 4` smoothness and strict convexity do not imply positive curvature. -/
theorem exists_smooth_strictConvex_not_positivelyCurved (d : ℕ) (hd : 4 ≤ d) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      finrank ℝ X = d ∧ IsSmoothSpace X ∧ StrictConvexSpace ℝ X ∧
        ¬ HasPositivelyCurvedSphere X := by
  obtain ⟨X, i1, i2, hr, hs, hc, S, hS, hM⟩ := exists_smooth_strictConvex_infinite_isMSet d hd
  have : FiniteDimensional ℝ X := FiniteDimensional.of_finrank_pos (by omega)
  exact ⟨X, i1, i2, hr, hs, hc, fun h => hS (hM.finite h)⟩

end InfiniteMidpointSets
