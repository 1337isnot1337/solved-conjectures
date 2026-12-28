import Conjectures.KleeTricotFlats.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Products, balls, cubes and bounded tiles

The dimension of the supporting cone is additive for products, it is at most one for a round ball,
and it does not increase when a tile is pulled back along a continuous open linear surjection. An
open subset of `ℝ^a` is a countable union of closed dyadic cubes with disjoint interiors. Together
these facts give, for `1 ≤ j ≤ s (s + 1) / 2`, a countable tiling of `ℝ^j` of order at most `s` with
a bounded tile.
-/

namespace KleeTricotFlats

open Set Topology Module

universe u v

section Cones

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem zero_mem_suppCone (C : Set E) (p : E) : (0 : E →ₗ[ℝ] ℝ) ∈ suppCone C p := by
  simp [suppCone]

theorem suppDim_univ (p : E) : suppDim (univ : Set E) p = 0 := by
  have h : suppCone (univ : Set E) p = {0} := by
    refine Subset.antisymm (fun g hg => ?_) (by simpa using zero_mem_suppCone univ p)
    ext v
    have h1 := hg (p + v) (mem_univ _)
    have h2 := hg (p - v) (mem_univ _)
    rw [map_add] at h1
    rw [map_sub] at h2
    simp only [LinearMap.zero_apply]
    linarith
  simp [suppDim, h]

/-- In a space of finite dimension `a` every supporting cone has dimension at most `a`. -/
theorem suppDim_le_finrank [FiniteDimensional ℝ E] (C : Set E) (p : E) :
    suppDim C p ≤ (finrank ℝ E : Cardinal) := by
  refine (Submodule.rank_le _).trans ?_
  rw [← finrank_eq_rank, ← Subspace.dual_finrank_eq (K := ℝ) (V := E)]

/-- At every point of the closed unit ball the supporting cone has dimension at most one. -/
theorem suppDim_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E} (hp : p ∈ Metric.closedBall (0 : E) 1) :
    suppDim (Metric.closedBall (0 : E) 1) p ≤ 1 := by
  have hp1 : ‖p‖ ≤ 1 := by simpa using hp
  have hsub : suppCone (Metric.closedBall (0 : E) 1) p ⊆
      Submodule.span ℝ {((innerSL ℝ p : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)} := by
    intro g hg
    set a := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap g) with ha
    have hga : ∀ x, g x = inner ℝ a x := fun x => by simp [ha]
    rcases eq_or_ne a 0 with h0 | h0
    · have : g = 0 := by ext x; simp [hga, h0]
      rw [this]; exact Submodule.zero_mem _
    have hna : 0 < ‖a‖ := norm_pos_iff.2 h0
    have h1 := hg (‖a‖⁻¹ • a) (by simp [norm_smul, hna.ne'])
    rw [hga, hga, inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 : ‖a‖ ≤ inner ℝ a p := by
      calc ‖a‖ = ‖a‖⁻¹ * ‖a‖ ^ 2 := by field_simp
        _ ≤ _ := h1
    -- equality in the Cauchy-Schwarz inequality
    have h3 : a = ‖a‖ • p := by
      have h4 : ‖a - ‖a‖ • p‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, norm_norm]
        have h5 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
        nlinarith [mul_le_mul_of_nonneg_left h2 hna.le, mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖a‖)]
      have h5 : ‖a - ‖a‖ • p‖ = 0 := by nlinarith [norm_nonneg (a - ‖a‖ • p)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h5)
    refine Submodule.mem_span_singleton.2 ⟨‖a‖, ?_⟩
    ext x
    rw [hga x]
    conv_rhs => rw [h3]
    simp [inner_smul_left]
  exact (Submodule.rank_mono (Submodule.span_le.2 hsub)).trans
    ((rank_span_le _).trans (by simp))

/-- A product of submodules is equivalent to the product of the two spaces. -/
def prodSubmoduleEquiv (p : Submodule ℝ E) (q : Submodule ℝ F) : p.prod q ≃ₗ[ℝ] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1, y.2), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mem_suppCone_prod {C : Set E} {D : Set F} {p : E} {q : F} (hp : p ∈ C) (hq : q ∈ D)
    (g : E →ₗ[ℝ] ℝ) (g' : F →ₗ[ℝ] ℝ) :
    g.coprod g' ∈ suppCone (C ×ˢ D) (p, q) ↔ g ∈ suppCone C p ∧ g' ∈ suppCone D q := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · simpa using h (x, q) ⟨hx, hq⟩
    · simpa using h (p, y) ⟨hp, hy⟩
  · rintro ⟨h, h'⟩ ⟨x, y⟩ ⟨hx, hy⟩
    simpa using add_le_add (h x hx) (h' y hy)

/-- The dimension of the supporting cone of a product is the sum of the two dimensions. -/
theorem suppDim_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {C : Set E} {D : Set F} {p : E} {q : F} (hp : p ∈ C) (hq : q ∈ D) :
    suppDim (C ×ˢ D) (p, q) =
      Cardinal.lift (suppDim C p) + Cardinal.lift (suppDim D q) := by
  set A := suppCone C p
  set B := suppCone D q
  let e : ((E →ₗ[ℝ] ℝ) × (F →ₗ[ℝ] ℝ)) ≃ₗ[ℝ] (E × F →ₗ[ℝ] ℝ) := LinearMap.coprodEquiv ℝ
  have himg : suppCone (C ×ˢ D) (p, q) = e '' (A ×ˢ B) := by
    ext g
    constructor
    · intro hg
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective g
      exact ⟨(a, b), (mem_suppCone_prod hp hq a b).1 hg, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact (mem_suppCone_prod hp hq a b).2 hab
  have hspan : Submodule.span ℝ (A ×ˢ B) = (Submodule.span ℝ A).prod (Submodule.span ℝ B) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx =>
      ⟨Submodule.subset_span hx.1, Submodule.subset_span hx.2⟩) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h1 : ((a, 0) : (E →ₗ[ℝ] ℝ) × (F →ₗ[ℝ] ℝ)) ∈ Submodule.span ℝ (A ×ˢ B) := by
      have : Submodule.span ℝ A ≤ (Submodule.span ℝ (A ×ˢ B)).comap (LinearMap.inl ℝ _ _) :=
        Submodule.span_le.2 fun x hx =>
          Submodule.subset_span ⟨hx, zero_mem_suppCone D q⟩
      exact this ha
    have h2 : ((0, b) : (E →ₗ[ℝ] ℝ) × (F →ₗ[ℝ] ℝ)) ∈ Submodule.span ℝ (A ×ˢ B) := by
      have : Submodule.span ℝ B ≤ (Submodule.span ℝ (A ×ˢ B)).comap (LinearMap.inr ℝ _ _) :=
        Submodule.span_le.2 fun x hx =>
          Submodule.subset_span ⟨zero_mem_suppCone C p, hx⟩
      exact this hb
    simpa using add_mem h1 h2
  have h1 : suppDim (C ×ˢ D) (p, q) =
      Module.rank ℝ ((Submodule.span ℝ A).prod (Submodule.span ℝ B)) := by
    rw [suppDim, himg, ← LinearEquiv.coe_coe, Submodule.span_image, hspan]
    exact (e.submoduleMap _).symm.rank_eq
  have := Module.Free.of_divisionRing ℝ ↥(Submodule.span ℝ A)
  have := Module.Free.of_divisionRing ℝ ↥(Submodule.span ℝ B)
  rw [h1, (prodSubmoduleEquiv _ _).rank_eq, rank_prod]
  rfl

end Cones

section Pullback

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Pulling a set back along a linear surjection does not increase the dimension of the supporting
cones. -/
theorem suppDim_preimage_le {X : Type u} {Y : Type v} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (π : X →ₗ[ℝ] Y) (hπ : Function.Surjective π) {T : Set Y} {p : X}
    (hp : π p ∈ T) {s : ℕ} (h : suppDim T (π p) ≤ s) : suppDim (π ⁻¹' T) p ≤ s := by
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hσ' : ∀ y, π (σ y) = y := fun y => LinearMap.congr_fun hσ y
  have hsub : suppCone (π ⁻¹' T) p ⊆ π.dualMap '' suppCone T (π p) := by
    intro g hg
    have hker : ∀ v, π v = 0 → g v = 0 := by
      intro v hv
      by_contra hne
      have h1 := hg (p + (1 / g v) • v) (by simpa [hv] using hp)
      rw [map_add, map_smul, smul_eq_mul, one_div_mul_cancel hne] at h1
      linarith
    have hfac : ∀ x, g (σ (π x)) = g x := fun x => by
      have := hker (x - σ (π x)) (by simp [hσ'])
      rw [map_sub] at this
      linarith
    refine ⟨g ∘ₗ σ, fun y hy => ?_, ?_⟩
    · simpa [hfac] using hg (σ y) (by simpa [hσ'] using hy)
    · ext x; simp [hfac]
  have h1 : Submodule.span ℝ (suppCone (π ⁻¹' T) p) ≤
      (Submodule.span ℝ (suppCone T (π p))).map π.dualMap := by
    rw [← Submodule.span_image]; exact Submodule.span_mono hsub
  have h2 := Submodule.rank_mono h1
  have h3 := lift_rank_map_le π.dualMap (Submodule.span ℝ (suppCone T (π p)))
  have h4 : Cardinal.lift.{u} (suppDim T (π p)) ≤ (s : Cardinal) := by
    simpa using Cardinal.lift_le.{u}.2 h
  have h5 := (Cardinal.lift_le.{v}.2 h2).trans (h3.trans h4)
  simpa [suppDim] using h5

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem IsBody.preimage {T : Set Y} (hT : IsBody T) (π : X →L[ℝ] Y) (hπ : Function.Surjective π)
    (ho : IsOpenMap π) : IsBody (π ⁻¹' T) where
  isClosed := hT.isClosed.preimage π.continuous
  convex := hT.convex.linear_preimage (π : X →ₗ[ℝ] Y)
  interior_nonempty := by
    rw [← ho.preimage_interior_eq_interior_preimage π.continuous]
    obtain ⟨y, hy⟩ := hT.interior_nonempty
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨x, hy⟩

/-- The preimages of the tiles under a continuous open linear surjection form a tiling. -/
theorem IsTiling.preimage {𝒯 : Set (Set Y)} (h : IsTiling 𝒯) (π : X →L[ℝ] Y)
    (hπ : Function.Surjective π) (ho : IsOpenMap π) : IsTiling ((fun T => π ⁻¹' T) '' 𝒯) where
  isBody := by
    rintro _ ⟨T, hT, rfl⟩
    exact (h.isBody T hT).preimage π hπ ho
  covers := by
    refine eq_univ_of_forall fun x => ?_
    have : π x ∈ ⋃₀ 𝒯 := h.covers ▸ mem_univ _
    obtain ⟨T, hT, hx⟩ := this
    exact ⟨_, ⟨T, hT, rfl⟩, hx⟩
  disjoint := by
    rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ hne
    simp only [← ho.preimage_interior_eq_interior_preimage π.continuous]
    exact (h.disjoint T hT T' hT' fun h => hne (by rw [h])).preimage _

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem HasOrderAtMost.preimage {𝒯 : Set (Set Y)} {s : ℕ} (h : HasOrderAtMost 𝒯 s)
    (π : X →ₗ[ℝ] Y) (hπ : Function.Surjective π) :
    HasOrderAtMost ((fun T => π ⁻¹' T) '' 𝒯) s := by
  rintro _ ⟨T, hT, rfl⟩ p hp
  exact suppDim_preimage_le π hπ hp (h T hT _ hp)

end Pullback

section Cubes

variable {a : ℕ}

/-- The closed dyadic cube of side `2⁻ⁿ` with lower corner `k / 2ⁿ`. -/
def cube (n : ℕ) (k : Fin a → ℤ) : Set (Fin a → ℝ) :=
  univ.pi fun i => Icc ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n)

theorem interior_cube (n : ℕ) (k : Fin a → ℤ) : interior (cube n k) =
    univ.pi fun i => Ioo ((k i : ℝ) / 2 ^ n) (((k i : ℝ) + 1) / 2 ^ n) := by
  rw [cube, interior_pi_set finite_univ]
  simp only [interior_Icc]

theorem isBody_cube (n : ℕ) (k : Fin a → ℤ) : IsBody (cube n k) where
  isClosed := isClosed_set_pi fun _ _ => isClosed_Icc
  convex := convex_pi fun _ _ => convex_Icc _ _
  interior_nonempty := by
    rw [interior_cube]
    refine univ_pi_nonempty_iff.2 fun i => nonempty_Ioo.2 ?_
    gcongr
    linarith

/-- If the interiors of two dyadic cubes meet, the smaller cube is contained in the larger one. -/
theorem cube_subset {n m : ℕ} {k l : Fin a → ℤ} (hnm : n ≤ m) {x : Fin a → ℝ}
    (hx : x ∈ interior (cube n k)) (hy : x ∈ interior (cube m l)) : cube m l ⊆ cube n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [interior_cube] at hx hy
  intro y hyc i _
  have h1 := hx i (mem_univ i)
  have h2 := hy i (mem_univ i)
  have h3 := hyc i (mem_univ i)
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  have hd : (0 : ℝ) < 2 ^ d := by positivity
  rw [mem_Ioo, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at h1 h2
  rw [mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at h3 ⊢
  have e : ∀ t : ℝ, t * 2 ^ (n + d) = t * 2 ^ n * 2 ^ d := fun t => by rw [pow_add]; ring
  simp only [e] at h2 h3
  have c1 : k i * 2 ^ d < l i + 1 := by
    have : (k i : ℝ) * 2 ^ d < l i + 1 := (mul_lt_mul_of_pos_right h1.1 hd).trans h2.2
    exact_mod_cast this
  have c2 : l i < (k i + 1) * 2 ^ d := by
    have : (l i : ℝ) < (k i + 1) * 2 ^ d := h2.1.trans (mul_lt_mul_of_pos_right h1.2 hd)
    exact_mod_cast this
  have c1' : (k i : ℝ) * 2 ^ d ≤ l i := by exact_mod_cast Int.lt_add_one_iff.1 c1
  have c2' : (l i : ℝ) + 1 ≤ (k i + 1) * 2 ^ d := by exact_mod_cast c2
  exact ⟨le_of_mul_le_mul_right (c1'.trans h3.1) hd, le_of_mul_le_mul_right (h3.2.trans c2') hd⟩

theorem cube_eq {n : ℕ} {k l : Fin a → ℤ} {x : Fin a → ℝ}
    (hx : x ∈ interior (cube n k)) (hy : x ∈ interior (cube n l)) : cube n k = cube n l :=
  (cube_subset le_rfl hy hx).antisymm (cube_subset le_rfl hx hy)

theorem exists_mem_cube (n : ℕ) (x : Fin a → ℝ) : ∃ k, x ∈ cube n k := by
  refine ⟨fun i => ⌊x i * 2 ^ n⌋, fun i _ => ?_⟩
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  rw [mem_Icc, div_le_iff₀ hn, le_div_iff₀ hn]
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

theorem cube_subset_ball {n : ℕ} {k : Fin a → ℤ} {x : Fin a → ℝ} (hx : x ∈ cube n k) {ε : ℝ}
    (hε : (1 / 2 : ℝ) ^ n < ε) : cube n k ⊆ Metric.ball x ε := by
  intro y hy
  have h0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [Metric.mem_ball]
  refine ((dist_pi_le_iff h0.le).2 fun i => ?_).trans_lt hε
  have h1 := hx i (mem_univ i)
  have h2 := hy i (mem_univ i)
  have h3 : ((k i : ℝ) + 1) / 2 ^ n = k i / 2 ^ n + (1 / 2) ^ n := by
    rw [add_div, one_div_pow]
  rw [mem_Icc, h3] at h1 h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Every open subset of `ℝ^a` is a countable union of closed cubes with pairwise disjoint
interiors. -/
theorem exists_cubes {U : Set (Fin a → ℝ)} (hU : IsOpen U) :
    ∃ 𝒬 : Set (Set (Fin a → ℝ)), 𝒬.Countable ∧ (∀ Q ∈ 𝒬, ∃ n k, Q = cube n k) ∧ ⋃₀ 𝒬 = U ∧
      ∀ Q ∈ 𝒬, ∀ R ∈ 𝒬, Q ≠ R → Disjoint (interior Q) (interior R) := by
  classical
  refine ⟨{Q | ∃ n k, Q = cube n k ∧ Q ⊆ U ∧ ∀ n' k', cube n' k' ⊆ U → Q ⊆ cube n' k' → n ≤ n'},
    ?_, ?_, ?_, ?_⟩
  · refine (countable_range fun p : ℕ × (Fin a → ℤ) => cube p.1 p.2).mono ?_
    rintro _ ⟨n, k, rfl, -⟩
    exact ⟨(n, k), rfl⟩
  · rintro _ ⟨n, k, rfl, -⟩
    exact ⟨n, k, rfl⟩
  · refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
    · rintro _ ⟨n, k, rfl, h, -⟩
      exact h
    have hex : ∃ n, ∃ k, x ∈ cube n k ∧ cube n k ⊆ U := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨k, hk⟩ := exists_mem_cube n x
      exact ⟨n, k, hk, (cube_subset_ball hk hn).trans hb⟩
    obtain ⟨k, hk, hkU⟩ := Nat.find_spec hex
    exact ⟨_, ⟨_, k, rfl, hkU, fun n' k' h1 h2 => Nat.find_min' hex ⟨k', h2 hk, h1⟩⟩, hk⟩
  · have key : ∀ n k n' k' x, n ≤ n' → cube n k ⊆ U →
        (∀ m l, cube m l ⊆ U → cube n' k' ⊆ cube m l → n' ≤ m) → x ∈ interior (cube n k) →
        x ∈ interior (cube (a := a) n' k') → cube n k = cube n' k' := by
      intro n k n' k' x hle hsub hmin h1 h2
      obtain rfl : n = n' := le_antisymm hle (hmin n k hsub (cube_subset hle h1 h2))
      exact cube_eq h1 h2
    rintro _ ⟨n, k, rfl, h1, h2⟩ _ ⟨n', k', rfl, h1', h2'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    rcases le_total n n' with h | h
    · exact key n k n' k' x h h1 h2' hx hx'
    · exact (key n' k' n k x h h1' h2 hx' hx).symm

/-- The tiling of `ℝ^a` by the unit cubes with integer corners. -/
theorem isTiling_unitCubes : IsTiling (range (cube (a := a) 0)) where
  isBody := by rintro _ ⟨k, rfl⟩; exact isBody_cube 0 k
  covers := eq_univ_of_forall fun x => by
    obtain ⟨k, hk⟩ := exists_mem_cube 0 x
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  disjoint := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne
    exact Set.disjoint_left.2 fun x hx hx' => hne (cube_eq hx hx')

theorem isBounded_cube (n : ℕ) (k : Fin a → ℤ) : Bornology.IsBounded (cube n k) :=
  Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc _ _

end Cubes

section Construction

/-- Round `d`-dimensional space. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The construction of the counterexample. Fill the complement of the unit ball `G` of `ℝ^d` by
cubes `Q`, and take all products `Q × F` and all products `G × T` with the tiles `T` of a given
tiling of `F` of order at most `s`. The result is a tiling of `ℝ^d × F` whose order is at most
`max d (s + 1)`. -/
theorem exists_ball_tiling {d s t : ℕ} {F : Type v} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {𝒯 : Set (Set F)}
    (hc : 𝒯.Countable) (h𝒯 : IsTiling 𝒯) (hs : HasOrderAtMost 𝒯 s) (hd : d ≤ t) (hst : s + 1 ≤ t) :
    ∃ 𝒬 : Set (Set (Euc d)), 𝒬.Countable ∧
      (∀ Q ∈ 𝒬, ∃ n k, Q = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' cube n k) ∧
      ⋃₀ 𝒬 = (Metric.closedBall 0 1)ᶜ ∧
      let 𝒮 := (fun Q => Q ×ˢ (univ : Set F)) '' 𝒬 ∪
        (fun T => Metric.closedBall (0 : Euc d) 1 ×ˢ T) '' 𝒯
      𝒮.Countable ∧ IsTiling 𝒮 ∧ HasOrderAtMost 𝒮 t := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let G := Metric.closedBall (0 : Euc d) 1
  have hU : IsOpen (e.symm ⁻¹' Gᶜ) := Metric.isClosed_closedBall.isOpen_compl.preimage
    e.symm.continuous
  obtain ⟨𝒬, hQc, hQcube, hQU, hQd⟩ := exists_cubes hU
  have hQsub : ∀ Q ∈ 𝒬, e ⁻¹' Q ⊆ Gᶜ := fun Q hQ x hx => by
    have : e x ∈ e.symm ⁻¹' Gᶜ := hQU ▸ mem_sUnion_of_mem hx hQ
    simpa using this
  have hQb : ∀ Q ∈ 𝒬, IsBody (e ⁻¹' Q) := fun Q hQ => by
    obtain ⟨n, k, rfl⟩ := hQcube Q hQ
    exact (isBody_cube n k).preimage (e : Euc d →L[ℝ] (Fin d → ℝ)) e.surjective
      e.toHomeomorph.isOpenMap
  have hGb : IsBody G := ⟨Metric.isClosed_closedBall, convex_closedBall _ _, by
    refine ⟨0, ?_⟩
    exact Metric.ball_subset_interior_closedBall (by simp)⟩
  refine ⟨(fun Q => e ⁻¹' Q) '' 𝒬, hQc.image _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨n, k, rfl⟩ := hQcube Q hQ
    exact ⟨n, k, rfl⟩
  · refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
    · rintro _ ⟨Q, hQ, rfl⟩
      exact hQsub Q hQ
    · have : e x ∈ ⋃₀ 𝒬 := by
        rw [hQU, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact hx
      obtain ⟨Q, hQ, hxQ⟩ := this
      exact ⟨_, ⟨Q, hQ, rfl⟩, hxQ⟩
  · exact ((hQc.image _).image _).union (hc.image _)
  · have hprod : ∀ {A : Set (Euc d)} {B : Set F}, IsBody A → IsBody B → IsBody (A ×ˢ B) :=
      fun hA hB => ⟨hA.isClosed.prod hB.isClosed, hA.convex.prod hB.convex, by
        rw [interior_prod_eq]; exact hA.interior_nonempty.prod hB.interior_nonempty⟩
    have hF : (interior (univ : Set F)).Nonempty := by
      rw [interior_univ]; exact ⟨0, mem_univ _⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ (⟨_, ⟨Q, hQ, rfl⟩, rfl⟩ | ⟨T, hT, rfl⟩)
      · exact hprod (hQb Q hQ) ⟨isClosed_univ, convex_univ, hF⟩
      · exact hprod hGb (h𝒯.isBody T hT)
    · refine eq_univ_of_forall fun ⟨x, y⟩ => ?_
      by_cases hx : x ∈ G
      · have : y ∈ ⋃₀ 𝒯 := h𝒯.covers ▸ mem_univ y
        obtain ⟨T, hT, hy⟩ := this
        exact ⟨_, Or.inr ⟨T, hT, rfl⟩, hx, hy⟩
      · have : e x ∈ ⋃₀ 𝒬 := by
          rw [hQU]
          rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
          exact hx
        obtain ⟨Q, hQ, hxQ⟩ := this
        exact ⟨_, Or.inl ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩, hxQ, mem_univ _⟩
    · have hQG : ∀ Q ∈ 𝒬, ∀ T : Set F,
          Disjoint (interior ((e ⁻¹' Q) ×ˢ (univ : Set F))) (interior (G ×ˢ T)) := by
        intro Q hQ T
        refine Set.disjoint_left.2 fun x hx hx' => ?_
        exact hQsub Q hQ (interior_subset hx).1 (interior_subset hx').1
      rintro _ (⟨_, ⟨Q, hQ, rfl⟩, rfl⟩ | ⟨T, hT, rfl⟩) _ (⟨_, ⟨Q', hQ', rfl⟩, rfl⟩ | ⟨T', hT', rfl⟩)
        hne
      · have h1 := hQd Q hQ Q' hQ' fun h => hne (by rw [h])
        simp only [interior_prod_eq]
        refine Set.disjoint_left.2 fun x hx hx' => ?_
        have hi : ∀ R : Set (Fin d → ℝ), interior (e ⁻¹' R) = e ⁻¹' interior R := fun R =>
          (e.toHomeomorph.preimage_interior R).symm
        exact Set.disjoint_left.1 h1 (by simpa [hi] using hx.1) (by simpa [hi] using hx'.1)
      · exact hQG Q hQ T'
      · exact (hQG Q' hQ' T).symm
      · have h1 := h𝒯.disjoint T hT T' hT' fun h => hne (by rw [h])
        simp only [interior_prod_eq]
        exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h1 hx.2 hx'.2
  · rintro _ (⟨_, ⟨Q, hQ, rfl⟩, rfl⟩ | ⟨T, hT, rfl⟩) ⟨x, y⟩ hp
    · have h1 := suppDim_prod hp.1 hp.2
      rw [suppDim_univ] at h1
      rw [h1]
      have h2 := suppDim_le_finrank (e ⁻¹' Q) x
      rw [finrank_euclideanSpace_fin] at h2
      have h3 : suppDim (e ⁻¹' Q) x ≤ (t : Cardinal) := h2.trans (by exact_mod_cast hd)
      simpa using Cardinal.lift_le.{v}.2 h3
    · have h1 := suppDim_prod hp.1 hp.2
      rw [h1]
      have h2 : Cardinal.lift.{v} (suppDim G x) ≤ 1 := by
        simpa using Cardinal.lift_le.{v}.2 (suppDim_closedBall hp.1)
      have h3 : Cardinal.lift.{0} (suppDim T y) ≤ (s : Cardinal) := by
        simpa using Cardinal.lift_le.{0}.2 (hs T hT y hp.2)
      calc _ ≤ (1 : Cardinal) + s := add_le_add h2 h3
        _ ≤ t := by rw [add_comm]; exact_mod_cast hst

/-- **Proposition 2.** For `1 ≤ s` and `j ≤ s (s + 1) / 2` there is a countable tiling of `ℝ^j` of
order at most `s` with a bounded tile. -/
theorem exists_tiling_bounded_tile {s : ℕ} (hs : 1 ≤ s) :
    ∀ j ≤ s * (s + 1) / 2, ∃ 𝒯 : Set (Set (Fin j → ℝ)), 𝒯.Countable ∧ IsTiling 𝒯 ∧
      HasOrderAtMost 𝒯 s ∧ ∃ T ∈ 𝒯, Bornology.IsBounded T := by
  have small : ∀ s j : ℕ, j ≤ s → ∃ 𝒯 : Set (Set (Fin j → ℝ)), 𝒯.Countable ∧ IsTiling 𝒯 ∧
      HasOrderAtMost 𝒯 s ∧ ∃ T ∈ 𝒯, Bornology.IsBounded T := by
    intro s j hj
    refine ⟨range (cube 0), countable_range _, isTiling_unitCubes, fun C _ p _ => ?_,
      _, ⟨0, rfl⟩, isBounded_cube 0 0⟩
    refine (suppDim_le_finrank C p).trans ?_
    rw [finrank_fin_fun]
    exact_mod_cast hj
  induction s, hs using Nat.le_induction with
  | base => intro j hj; exact small 1 j (by omega)
  | succ s hs ih =>
    intro j hj
    rcases le_or_gt j (s + 1) with h | h
    · exact small _ _ h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.le
    have hi : i ≤ s * (s + 1) / 2 := by
      have e : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
      omega
    obtain ⟨𝒯, hc, h𝒯, ho, T, hT, hTb⟩ := ih i hi
    obtain ⟨𝒬, -, -, -, h1, h2, h3⟩ :=
      exists_ball_tiling (d := s + 1) (t := s + 1) hc h𝒯 ho le_rfl le_rfl
    let e : (Fin (s + 1 + i) → ℝ) ≃L[ℝ] Euc (s + 1) × (Fin i → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    refine ⟨_, h1.image _, h2.preimage (e : (Fin (s + 1 + i) → ℝ) →L[ℝ] _) e.surjective
      e.toHomeomorph.isOpenMap, h3.preimage (e : (Fin (s + 1 + i) → ℝ) →ₗ[ℝ] _) e.surjective,
      _, ⟨_, Or.inr ⟨T, hT, rfl⟩, rfl⟩, ?_⟩
    have hGT : Bornology.IsBounded (Metric.closedBall (0 : Euc (s + 1)) 1 ×ˢ T) :=
      Metric.isBounded_closedBall.prod hTb
    have hb := (ContinuousLinearMap.lipschitzWith
      (e.symm : Euc (s + 1) × (Fin i → ℝ) →L[ℝ] (Fin (s + 1 + i) → ℝ))).isBounded_image hGT
    rwa [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.image_symm_eq_preimage] at hb

end Construction

end KleeTricotFlats
