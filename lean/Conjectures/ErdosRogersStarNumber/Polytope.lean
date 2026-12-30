import Conjectures.ErdosRogersStarNumber.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Polytopes and their exposed faces

The convex hull of a finite set is cut out by finitely many linear inequalities. We prove this by
eliminating one generator of a finitely generated cone at a time. Exposed faces of polytopes are
polytopes.
-/

open Set Metric Topology Pointwise
open scoped NNReal

namespace ErdosRogersStarNumber

section Cone

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- A finitely generated cone is cut out by finitely many linear inequalities. -/
theorem exists_dual_cone (s : Finset M) : ∃ N : Finset (Module.Dual ℝ M),
    ∀ z, z ∈ Submodule.span ℝ≥0 (s : Set M) ↔ ∀ n ∈ N, 0 ≤ n z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let b := Module.finBasis ℝ M
    refine ⟨Finset.univ.image (fun i => b.coord i) ∪ Finset.univ.image fun i => -b.coord i,
      fun z => ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot]
    constructor
    · rintro rfl n _; simp
    · intro h
      refine b.ext_elem fun i => ?_
      have h1 := h (b.coord i) (by simp)
      have h2 := h (-b.coord i) (by simp)
      simp only [Module.Basis.coord_apply, LinearMap.neg_apply] at h1 h2
      simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      linarith
  | insert g s _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N.filter (fun n => 0 ≤ n g) ∪
      ((N.filter fun n => 0 < n g) ×ˢ (N.filter fun n => n g < 0)).image
        fun p => p.1 g • p.2 - p.2 g • p.1, fun z => ?_⟩
    rw [Finset.coe_insert, Submodule.mem_span_insert]
    constructor
    · rintro ⟨a, w, hw, rfl⟩ n hn
      rw [hN] at hw
      have ha : (0 : ℝ) ≤ a := a.2
      have hag : ∀ n : Module.Dual ℝ M, n (a • g + w) = a * n g + n w := fun n => by
        rw [map_add, NNReal.smul_def, map_smul, smul_eq_mul]
      rcases Finset.mem_union.1 hn with hn | hn
      · rw [Finset.mem_filter] at hn
        rw [hag]
        have := hw n hn.1
        have := mul_nonneg ha hn.2
        linarith
      · obtain ⟨⟨n₁, n₂⟩, hp, rfl⟩ := Finset.mem_image.1 hn
        simp only [Finset.mem_product, Finset.mem_filter] at hp
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hag, hag]
        simp only [smul_eq_mul]
        have h1 := mul_nonneg hp.1.2.le (hw n₂ hp.2.1)
        have h2 := mul_nonneg (neg_nonneg.2 hp.2.2.le) (hw n₁ hp.1.1)
        nlinarith
    · intro h
      -- the largest lower bound for the coefficient of `g`
      set A : Finset ℝ := insert 0 ((N.filter fun n => n g < 0).image fun n => n z / n g)
      have hA : A.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
      set t := A.max' hA
      have ht0 : 0 ≤ t := A.le_max' _ (Finset.mem_insert_self _ _)
      refine ⟨⟨t, ht0⟩, z - t • g, (hN _).2 fun n hn => ?_, (add_sub_cancel (t • g) z).symm⟩
      rw [map_sub, map_smul, smul_eq_mul]
      rcases lt_trichotomy (n g) 0 with hg | hg | hg
      · have h1 : n z / n g ≤ t := A.le_max' _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨hn, hg⟩, rfl⟩))
        rw [div_le_iff_of_neg hg] at h1
        linarith
      · have := h n (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn, hg.ge⟩))
        rw [hg, mul_zero, sub_zero]; exact this
      · have h2 : t ≤ n z / n g := by
          refine A.max'_le hA _ fun y hy => ?_
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact div_nonneg (h n (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hn, hg.le⟩))) hg.le
          · obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.1 hy
            rw [Finset.mem_filter] at hn₂
            have h3 := h (n g • n₂ - n₂ g • n) (Finset.mem_union_right _ (Finset.mem_image.2
              ⟨(n, n₂), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hn, hg⟩,
                Finset.mem_filter.2 hn₂⟩, rfl⟩))
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h3
            rw [div_le_iff_of_neg hn₂.2, div_mul_eq_mul_div, div_le_iff₀ hg]
            linarith
        rw [le_div_iff₀ hg] at h2
        linarith

end Cone

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points where a linear functional attains its maximum on a set. -/
def face (Q : Set E) (n : E) : Set E := {q ∈ Q | ∀ q' ∈ Q, inner ℝ n q' ≤ inner ℝ n q}

theorem face_subset (Q : Set E) (n : E) : face Q n ⊆ Q := sep_subset _ _

theorem face_smul {Q : Set E} {m : ℝ} (hm : 0 < m) (n : E) : face (m • Q) n = m • face Q n := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hm.ne']
  simp only [face, Set.mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hm.ne']
  refine and_congr_right fun _ => ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · have := h (m • q) (by rwa [inv_smul_smul₀ hm.ne'])
    rw [real_inner_smul_right] at this ⊢
    rwa [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  · have := h _ hq
    rw [real_inner_smul_right, real_inner_smul_right] at this
    exact le_of_mul_le_mul_left this (inv_pos.2 hm)

theorem exists_mem_face {Q : Set E} (hQ : IsCompact Q) (hne : Q.Nonempty) (n : E) :
    (face Q n).Nonempty := by
  obtain ⟨q, hq, h⟩ := hQ.exists_isMaxOn hne
    (by fun_prop : Continuous fun z : E => inner ℝ n z).continuousOn
  exact ⟨q, hq, fun q' hq' => h hq'⟩

theorem IsPolytope.isCompact {Q : Set E} (h : IsPolytope Q) : IsCompact Q := by
  obtain ⟨s, hs, rfl⟩ := h
  exact hs.isCompact_convexHull ℝ

theorem IsPolytope.convex {Q : Set E} (h : IsPolytope Q) : Convex ℝ Q := by
  obtain ⟨s, hs, rfl⟩ := h
  exact convex_convexHull ℝ s

theorem IsPolytope.smul {Q : Set E} (h : IsPolytope Q) (m : ℝ) : IsPolytope (m • Q) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨m • s, hs.smul_set, (convexHull_smul _ _).symm⟩

/-- Exposed faces of polytopes are polytopes. -/
theorem IsPolytope.face {Q : Set E} (h : IsPolytope Q) (n : E) : IsPolytope (face Q n) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨{q ∈ s | ∀ q' ∈ s, inner ℝ n q' ≤ inner ℝ n q}, hs.subset (sep_subset _ _), ?_⟩
  have hmax : ∀ q, (∀ q' ∈ s, inner ℝ n q' ≤ inner ℝ n q) →
      ∀ q' ∈ convexHull ℝ s, inner ℝ n q' ≤ inner ℝ n q := by
    intro q hq q' hq'
    have hconv : Convex ℝ {z : E | inner ℝ n z ≤ inner ℝ n q} :=
      convex_halfSpace_le (innerₛₗ ℝ n).isLinear _
    exact convexHull_min hq hconv hq'
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro z ⟨hz, hzm⟩
    obtain ⟨ι, _, w, x, hw, hw1, hx, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hz
    set z := ∑ i, w i • x i with hzdef
    have h1 : ∑ i, w i * (inner ℝ n z - inner ℝ n (x i)) = 0 := by
      have : inner ℝ n z = ∑ i, w i * inner ℝ n (x i) := by
        rw [hzdef, inner_sum]; simp only [real_inner_smul_right]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, ← this, sub_self]
    have h2 : ∀ i, 0 ≤ w i * (inner ℝ n z - inner ℝ n (x i)) := fun i =>
      mul_nonneg (hw i) (sub_nonneg.2 (hzm _ (subset_convexHull ℝ s (hx i))))
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h2 i).1 h1
    have h4 : z = ∑ i ∈ Finset.univ.filter fun i => w i ≠ 0, w i • x i := by
      rw [hzdef, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [not_not.1 h, zero_smul]
    rw [h4]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) ?_ fun i hi => ?_
    · rw [Finset.sum_filter_ne_zero, hw1]
    · refine subset_convexHull ℝ _ ⟨hx i, fun q' hq' => ?_⟩
      have h5 := (mul_eq_zero.1 (h3 i (Finset.mem_univ _))).resolve_left (Finset.mem_filter.1 hi).2
      rw [← sub_eq_zero.1 h5]
      exact hzm _ (subset_convexHull ℝ s hq')
  · rintro q ⟨hq, hq'⟩
    exact ⟨subset_convexHull ℝ s hq, hmax q hq'⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ s hx.1 hy.1 ha hb hab, fun q hq => ?_⟩
    have h1 := hx.2 q hq
    have h2 := hy.2 q hq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc inner ℝ n q = a * inner ℝ n q + b * inner ℝ n q := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := by gcongr

/-- A polytope in a translate of the subspace `V` is cut out there by finitely many inequalities
with nonzero normals in `V`. The right sides are the maxima on the polytope. -/
theorem IsPolytope.exists_normals [FiniteDimensional ℝ E] {Q : Set E} (h : IsPolytope Q)
    {V : Submodule ℝ E} {q₀ : E} (hq₀ : q₀ ∈ Q) :
    ∃ N : Finset E, (∀ n ∈ N, n ∈ V ∧ n ≠ 0) ∧
      ∀ z, z - q₀ ∈ V → (∀ n ∈ N, ∃ q ∈ Q, q - q₀ ∈ V ∧ inner ℝ n z ≤ inner ℝ n q) → z ∈ Q := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨N, hN⟩ := exists_dual_cone (hs.toFinset.image fun q => ((q, 1) : E × ℝ))
  set C := Submodule.span ℝ≥0 ((hs.toFinset.image fun q => ((q, 1) : E × ℝ) : Finset (E × ℝ)) :
    Set (E × ℝ)) with hC
  have h1 : ∀ q ∈ convexHull ℝ s, ((q, 1) : E × ℝ) ∈ C := by
    intro q hq
    rw [hN]
    intro n hn
    have hconv : Convex ℝ {z : E | 0 ≤ n (z, 1)} := by
      intro x hx y hy a b ha hb hab
      have : ((a • x + b • y, 1) : E × ℝ) = a • (x, 1) + b • (y, 1) := by
        ext <;> simp [hab]
      change 0 ≤ n _
      rw [this, map_add, map_smul, map_smul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    refine convexHull_min (fun q hq => ?_) hconv hq
    exact (hN _).1 (Submodule.subset_span (by simpa using hq)) n hn
  have h2 : ∀ p ∈ C, 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 0) ∧ (0 < p.2 → p.2⁻¹ • p.1 ∈ convexHull ℝ s) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      exact ⟨zero_le_one, fun h => absurd h one_ne_zero, fun _ => by
        simpa using subset_convexHull ℝ s (hs.mem_toFinset.1 hq)⟩
    | zero => exact ⟨le_rfl, fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩
    | add x y _ _ hx hy =>
      obtain ⟨x1, x2, x3⟩ := hx
      obtain ⟨y1, y2, y3⟩ := hy
      refine ⟨add_nonneg x1 y1, fun h => ?_, fun h => ?_⟩
      · have h : x.2 + y.2 = 0 := h
        change x.1 + y.1 = 0
        rw [x2 (by linarith), y2 (by linarith), add_zero]
      · change 0 < x.2 + y.2 at h
        change (x.2 + y.2)⁻¹ • (x.1 + y.1) ∈ _
        rcases x1.eq_or_lt with hx0 | hx0
        · rw [← hx0, x2 hx0.symm, zero_add, zero_add]
          exact y3 (by linarith)
        rcases y1.eq_or_lt with hy0 | hy0
        · rw [← hy0, y2 hy0.symm, add_zero, add_zero]
          exact x3 hx0
        have := convex_convexHull ℝ s (x3 hx0) (y3 hy0)
          (div_nonneg x1 h.le) (div_nonneg y1 h.le) (by field_simp)
        convert this using 1
        rw [smul_smul, smul_smul, smul_add]
        congr 2 <;> field_simp
    | smul a x _ hx =>
      obtain ⟨x1, x2, x3⟩ := hx
      have ha : (0 : ℝ) ≤ a := a.2
      refine ⟨mul_nonneg ha x1, fun h => ?_, fun h => ?_⟩
      · change (a : ℝ) • x.1 = 0
        rcases mul_eq_zero.1 (h : (a : ℝ) * x.2 = 0) with h | h
        · rw [h, zero_smul]
        · rw [x2 h, smul_zero]
      · change 0 < (a : ℝ) * x.2 at h
        change ((a : ℝ) * x.2)⁻¹ • ((a : ℝ) • x.1) ∈ _
        have ha0 : (a : ℝ) ≠ 0 := fun h0 => by simp [h0] at h
        have hx0 : 0 < x.2 := (mul_pos_iff_of_pos_left (lt_of_le_of_ne ha (Ne.symm ha0))).1 h
        rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha0, one_mul]
        exact x3 hx0
  -- the functionals on the space itself, projected to `V`
  let ν : Module.Dual ℝ (E × ℝ) → E := fun n =>
    V.starProjection ((InnerProductSpace.toDual ℝ E).symm
      (LinearMap.toContinuousLinearMap (n ∘ₗ LinearMap.inl ℝ E ℝ)))
  have hν : ∀ n : Module.Dual ℝ (E × ℝ), ∀ z q, z - q₀ ∈ V → q - q₀ ∈ V →
      n (z, 1) - n (q, 1) = inner ℝ (ν n) z - inner ℝ (ν n) q := by
    intro n z q hz hq
    have hzq : z - q ∈ V := by simpa using V.sub_mem hz hq
    have h3 : n (z, 1) - n (q, 1) = n (z - q, 0) := by rw [← map_sub]; simp
    rw [h3, ← inner_sub_right]
    simp only [ν]
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hzq,
      InnerProductSpace.toDual_symm_apply]
    simp
  refine ⟨(N.image fun n => -ν n).filter (· ≠ 0), fun n hn => ?_, fun z hz hle => ?_⟩
  · obtain ⟨hn, hn0⟩ := Finset.mem_filter.1 hn
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨V.neg_mem (Submodule.starProjection_apply_mem _ _), hn0⟩
  · have h3 : ((z, 1) : E × ℝ) ∈ C := by
      rw [hN]
      intro n hn
      by_cases h0 : ν n = 0
      · have h4 := hν n z q₀ hz (by simp)
        rw [h0, inner_zero_left, inner_zero_left, sub_self, sub_eq_zero] at h4
        rw [h4]
        exact (hN _).1 (h1 q₀ hq₀) n hn
      · obtain ⟨q, hq, hqV, h4⟩ := hle (-ν n) (Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ hn, neg_ne_zero.2 h0⟩)
        have h5 := hν n z q hz hqV
        rw [inner_neg_left, inner_neg_left] at h4
        have h6 := (hN _).1 (h1 q hq) n hn
        linarith
    have := (h2 _ h3).2.2 one_pos
    simpa using this

end Polytope

end ErdosRogersStarNumber
