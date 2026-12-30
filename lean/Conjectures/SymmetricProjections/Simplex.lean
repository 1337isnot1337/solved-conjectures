import Conjectures.SymmetricProjections.MaxPoints
import Mathlib.Data.Fintype.EquivFin

/-!
# The maximum points form a regular simplex

Suppose that `N x • x + C x = w` for all points `x` of an orbit of an irreducible group, where `C`
is symmetric and `w ≠ 0`. Then the orbit is the vertex set of a regular simplex and the group is
finite (`exists_simplex`).
-/

set_option linter.unusedSectionVars false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The points `x i` are the vertices of a regular simplex in the unit sphere of `u^⊥`, and the
group `H` acts transitively on them. -/
structure Simplex (H : Subgroup (Q E)) (u : E) {ι : Type*} [Fintype ι] (x : ι → E) (s : ℝ) :
    Prop where
  norm : ∀ i, ‖x i‖ = 1
  orth : ∀ i, ⟪u, x i⟫ = 0
  inner : ∀ i j, i ≠ j → ⟪x i, x j⟫ = s
  lt : s < 1
  sum : ∑ i, x i = 0
  card : 4 ≤ Fintype.card ι
  span : ∀ z, ⟪u, z⟫ = 0 → (∀ i, ⟪x i, z⟫ = 0) → z = 0
  act : ∀ φ ∈ H, ∃ σ : Equiv.Perm ι, ∀ i, φ (x i) = x (σ i)
  trans : ∀ i j, ∃ φ ∈ H, φ (x i) = x j

/-- A set of unit vectors with a constant inner product is finite. -/
lemma finite_of_inner {O : Set E} (h1 : ∀ x ∈ O, ‖x‖ = 1) {s : ℝ} (hs : s < 1)
    (h2 : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ⟪x, y⟫ = s) : O.Finite := by
  by_contra hinf
  have hinf : O.Infinite := hinf
  set f := hinf.natEmbedding
  obtain ⟨a, -, σ, hσ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun n => (f n : E)) fun n => by simpa using h1 _ (f n).2
  have hlim' := hlim.comp (tendsto_add_atTop_nat 1)
  have h3 := hlim.inner (𝕜 := ℝ) hlim'
  have h4 : ∀ n, ⟪((fun n => (f n : E)) ∘ σ) n,
      (((fun n => (f n : E)) ∘ σ) ∘ fun a => a + 1) n⟫ = s := by
    intro n
    refine h2 _ (f _).2 _ (f _).2 fun h => ?_
    exact absurd (hσ.injective (f.injective (Subtype.ext h))) (Nat.succ_ne_self n).symm
  simp_rw [h4] at h3
  have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h6 : ‖a‖ = 1 := tendsto_nhds_unique hlim.norm (by
    have : ∀ n, ‖((fun n => (f n : E)) ∘ σ) n‖ = 1 := fun n => h1 _ (f _).2
    simp_rw [this]; exact tendsto_const_nhds)
  rw [real_inner_self_eq_norm_sq, h6] at h5
  norm_num at h5
  linarith

/-- The inner products of three points are equal. -/
lemma three_inner {u x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hux : ⟪u, x⟫ = 0) (huy : ⟪u, y⟫ = 0) (huz : ⟪u, z⟫ = 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : ∀ p, ⟪u, p⟫ = 0 → ∃ N : E → ℝ, ⟪p, x - y⟫ = (N y - N x) * ⟪x, y⟫ ∧
      ⟪p, y - z⟫ = (N z - N y) * ⟪y, z⟫ ∧ ⟪p, z - x⟫ = (N x - N z) * ⟪x, z⟫) :
    ⟪x, y⟫ = ⟪x, z⟫ := by
  have ne0 : ∀ {a b : E}, ⟪u, a⟫ = 0 → ⟪u, b⟫ = 0 → a ≠ b →
      (∀ p, ⟪u, p⟫ = 0 → ⟪p, a - b⟫ = 0) → False := fun {a b} ha hb hab h => by
    have := h (a - b) (by rw [inner_sub_right, ha, hb, sub_zero])
    exact hab (sub_eq_zero.1 (inner_self_eq_zero.1 this))
  have s1 : ⟪x, y⟫ ≠ 0 := fun h0 => ne0 hux huy hxy fun p hp => by
    obtain ⟨N, h1, -, -⟩ := h p hp; rw [h1, h0, mul_zero]
  have s2 : ⟪y, z⟫ ≠ 0 := fun h0 => ne0 huy huz hyz fun p hp => by
    obtain ⟨N, -, h1, -⟩ := h p hp; rw [h1, h0, mul_zero]
  have s3 : ⟪x, z⟫ ≠ 0 := fun h0 => ne0 huz hux hxz.symm fun p hp => by
    obtain ⟨N, -, -, h1⟩ := h p hp; rw [h1, h0, mul_zero]
  have l1 := (inner_lt_one_iff_real_of_norm_eq_one hx hy).2 hxy
  have l2 := (inner_lt_one_iff_real_of_norm_eq_one hy hz).2 hyz
  have l3 := (inner_lt_one_iff_real_of_norm_eq_one hx hz).2 hxz
  set d := ⟪x, y⟫⁻¹ • (x - y) + ⟪y, z⟫⁻¹ • (y - z) + ⟪x, z⟫⁻¹ • (z - x) with hd
  have hd0 : d = 0 := by
    have hud : ⟪u, d⟫ = 0 := by
      simp only [hd, inner_add_right, inner_smul_right, inner_sub_right, hux, huy, huz]; ring
    obtain ⟨N, h1, h2, h3⟩ := h d hud
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    nth_rw 2 [hd]
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h1, h2, h3]
    field_simp; ring
  have ex : ⟪x, d⟫ = 0 := by rw [hd0, inner_zero_right]
  have ey : ⟪y, d⟫ = 0 := by rw [hd0, inner_zero_right]
  have ez : ⟪z, d⟫ = 0 := by rw [hd0, inner_zero_right]
  simp only [hd, inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    hx, hy, hz, real_inner_comm x y, real_inner_comm x z, real_inner_comm y z] at ex ey ez
  set a := ⟪x, y⟫⁻¹ - ⟪x, z⟫⁻¹ with ha
  set b := ⟪y, z⟫⁻¹ - ⟪x, y⟫⁻¹ with hb
  have e1 : b * (1 - ⟪x, y⟫) = (a + b) * (1 - ⟪x, z⟫) := by rw [ha, hb]; linarith
  have e2 : a * (1 - ⟪x, y⟫) = (a + b) * (1 - ⟪y, z⟫) := by rw [ha, hb]; linarith
  have e3 : a * (1 - ⟪x, z⟫) = -b * (1 - ⟪y, z⟫) := by rw [ha, hb]; linarith
  have ha0 : a = 0 := by
    have p1 : 0 < 1 - ⟪x, y⟫ := by linarith
    have p2 : 0 < 1 - ⟪y, z⟫ := by linarith
    have p3 : 0 < 1 - ⟪x, z⟫ := by linarith
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · have h2 : a + b < 0 := by
        by_contra h2
        have := mul_nonneg (not_lt.1 h2) p2.le
        have := mul_neg_of_neg_of_pos h1 p1
        linarith
      have h3 : b < 0 := by
        by_contra h3
        have := mul_nonneg (not_lt.1 h3) p1.le
        have := mul_neg_of_neg_of_pos h2 p3
        linarith
      have := mul_neg_of_neg_of_pos h1 p3
      have := mul_neg_of_neg_of_pos h3 p2
      linarith
    · exact h1
    · have h2 : 0 < a + b := by
        by_contra h2
        have := mul_nonneg (neg_nonneg.2 (not_lt.1 h2)) p2.le
        have := mul_pos h1 p1
        linarith
      have h3 : 0 < b := by
        by_contra h3
        have := mul_nonneg (neg_nonneg.2 (not_lt.1 h3)) p1.le
        have := mul_pos h2 p3
        linarith
      have := mul_pos h1 p3
      have := mul_pos h3 p2
      linarith
  exact inv_injective (sub_eq_zero.1 ha0)

/-- The equation at the maximum points gives a similar equation for every vector of `u^⊥`. -/
lemma every_vector {H : Subgroup (Q E)} {u : E} (hH : Irr H u) {x₀ w : E} {N : E → ℝ}
    {C : E →L[ℝ] E} (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) (hw0 : w ≠ 0) (huw : ⟪u, w⟫ = 0)
    (h : ∀ φ ∈ H, N (φ x₀) • φ x₀ + C (φ x₀) = w) {p : E} (hp : ⟪u, p⟫ = 0) :
    ∃ (N' : E → ℝ) (C' : E →L[ℝ] E), (∀ a b, ⟪C' a, b⟫ = ⟪a, C' b⟫) ∧
      ∀ φ ∈ H, N' (φ x₀) • φ x₀ + C' (φ x₀) = p := by
  let W : Submodule ℝ E :=
    { carrier := {p | ⟪u, p⟫ = 0 ∧ ∃ (N' : E → ℝ) (C' : E →L[ℝ] E),
        (∀ a b, ⟪C' a, b⟫ = ⟪a, C' b⟫) ∧ ∀ φ ∈ H, N' (φ x₀) • φ x₀ + C' (φ x₀) = p}
      zero_mem' := ⟨inner_zero_right _, 0, 0, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨ha, N₁, C₁, h1, h2⟩ ⟨hb, N₂, C₂, h3, h4⟩
        refine ⟨by rw [inner_add_right, ha, hb, add_zero], N₁ + N₂, C₁ + C₂, fun a b => ?_,
          fun φ hφ => ?_⟩
        · rw [add_apply, add_apply, inner_add_left, inner_add_right, h1, h3]
        · rw [← h2 φ hφ, ← h4 φ hφ, add_apply, Pi.add_apply, add_smul]; abel
      smul_mem' := by
        rintro c a ⟨ha, N₁, C₁, h1, h2⟩
        refine ⟨by rw [inner_smul_right, ha, mul_zero], c • N₁, c • C₁, fun a b => ?_,
          fun φ hφ => ?_⟩
        · rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, h1]; rfl
        · rw [← h2 φ hφ, smul_apply, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul] }
  have hW : ∀ φ ∈ H, ∀ x ∈ W, φ x ∈ W := by
    rintro φ hφ a ⟨ha, N₁, C₁, h1, h2⟩
    refine ⟨by rw [inner_inv_fix (hH.fix φ hφ), ha], fun y => N₁ (φ⁻¹ y),
      (φ : E →L[ℝ] E) ∘L C₁ ∘L ((φ⁻¹ : Q E) : E →L[ℝ] E), fun a b => ?_, fun ψ hψ => ?_⟩
    · simp only [ContinuousLinearMap.comp_apply]
      rw [Q_inner_left, h1, ← Q_inner φ, Q_apply_inv]
    · have h3 := h2 (φ⁻¹ * ψ) (H.mul_mem (H.inv_mem hφ) hψ)
      rw [Q_mul] at h3
      simp only [ContinuousLinearMap.comp_apply]
      rw [← h3, map_add, map_smul, Q_apply_inv]
  have hwW : w ∈ W := ⟨huw, N, C, hC, h⟩
  rcases hH.irr W (fun x hx => hx.1) hW with h1 | h1
  · rw [h1] at hwW
    exact absurd (by simpa using hwW) hw0
  · exact (h1 p hp).2

/-- The orbit is the vertex set of a regular simplex, and the group is finite. -/
theorem exists_simplex (hE : 4 ≤ Module.finrank ℝ E) {H : Subgroup (Q E)} {u : E} (hu : ‖u‖ = 1)
    (hH : Irr H u) {x₀ w : E} (hx₀ : ‖x₀‖ = 1) (hux₀ : ⟪u, x₀⟫ = 0) {N : E → ℝ}
    {C : E →L[ℝ] E} (hC : ∀ a b, ⟪C a, b⟫ = ⟪a, C b⟫) (hw0 : w ≠ 0) (huw : ⟪u, w⟫ = 0)
    (h : ∀ φ ∈ H, N (φ x₀) • φ x₀ + C (φ x₀) = w) :
    Finite H ∧ ∃ (n : ℕ) (x : Fin n → E) (s : ℝ), Simplex H u x s ∧
      ∀ i, ∃ φ ∈ H, x i = φ x₀ := by
  set O : Set E := {y | ∃ φ ∈ H, φ x₀ = y} with hO
  have hO1 : ∀ y ∈ O, ‖y‖ = 1 := by rintro _ ⟨φ, -, rfl⟩; rw [Q_norm, hx₀]
  have hOu : ∀ y ∈ O, ⟪u, y⟫ = 0 := by
    rintro _ ⟨φ, hφ, rfl⟩; rw [inner_inv_fix (hH.fix φ hφ), hux₀]
  have hx₀O : x₀ ∈ O := ⟨1, H.one_mem, rfl⟩
  have hOact : ∀ φ ∈ H, ∀ y ∈ O, φ y ∈ O := by
    rintro φ hφ _ ⟨ψ, hψ, rfl⟩; exact ⟨φ * ψ, H.mul_mem hφ hψ, rfl⟩
  have hx₀0 : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hx₀]; exact one_ne_zero
  have hspan : ∀ z, ⟪u, z⟫ = 0 → (∀ y ∈ O, ⟪y, z⟫ = 0) → z = 0 := fun z hz h1 =>
    hH.orbit_total hx₀0 hux₀ hz fun φ hφ => by rw [real_inner_comm]; exact h1 _ ⟨φ, hφ, rfl⟩
  -- the equation for the differences
  have hdiff : ∀ p, ⟪u, p⟫ = 0 → ∃ N' : E → ℝ, ∀ x ∈ O, ∀ y ∈ O,
      ⟪p, x - y⟫ = (N' y - N' x) * ⟪x, y⟫ := by
    intro p hp
    obtain ⟨N', C', h1, h2⟩ := every_vector hH hC hw0 huw h hp
    refine ⟨N', ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    have e1 : ⟪p, φ x₀⟫ = N' (ψ x₀) * ⟪φ x₀, ψ x₀⟫ + ⟪C' (φ x₀), ψ x₀⟫ := by
      rw [← h2 ψ hψ, inner_add_left, inner_smul_left, real_inner_comm (φ x₀) (ψ x₀), h1,
        real_inner_comm (C' (φ x₀)) (ψ x₀)]; rfl
    have e2 : ⟪p, ψ x₀⟫ = N' (φ x₀) * ⟪φ x₀, ψ x₀⟫ + ⟪C' (φ x₀), ψ x₀⟫ := by
      rw [← h2 φ hφ, inner_add_left, inner_smul_left]; rfl
    rw [inner_sub_right, e1, e2]; ring
  have hthree : ∀ x ∈ O, ∀ y ∈ O, ∀ z ∈ O, x ≠ y → x ≠ z → ⟪x, y⟫ = ⟪x, z⟫ := by
    intro x hx y hy z hz hxy hxz
    rcases eq_or_ne y z with rfl | hyz
    · rfl
    refine three_inner (hO1 x hx) (hO1 y hy) (hO1 z hz) (hOu x hx)
      (hOu y hy) (hOu z hz) hxy hxz hyz fun p hp => ?_
    obtain ⟨N', h1⟩ := hdiff p hp
    exact ⟨N', h1 x hx y hy, h1 y hy z hz, by rw [h1 z hz x hx, real_inner_comm]⟩
  -- a second point of the orbit
  obtain ⟨x₁, hx₁, hne⟩ : ∃ x₁ ∈ O, x₁ ≠ x₀ := by
    by_contra! hcon
    refine hx₀0 (hH.fixed_eq_zero (by omega) hux₀ fun φ hφ => hcon _ ⟨φ, hφ, rfl⟩)
  set s := ⟪x₀, x₁⟫ with hs
  have hs1 : s < 1 := (inner_lt_one_iff_real_of_norm_eq_one hx₀ (hO1 _ hx₁)).2 hne.symm
  have hinner : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → ⟪x, y⟫ = s := by
    intro x hx y hy hxy
    rcases eq_or_ne x x₀ with rfl | h1
    · exact hthree _ hx y hy x₁ hx₁ hxy hne.symm
    · rw [hthree x hx y hy x₀ hx₀O hxy h1, real_inner_comm]
      exact hthree _ hx₀O x hx x₁ hx₁ h1.symm hne.symm
  have hfin : O.Finite := finite_of_inner hO1 hs1 hinner
  have := hfin.fintype
  -- the group is finite
  have hactfin : Finite H := by
    let F : H → (O → O) := fun φ y => ⟨(φ : Q E) y, hOact φ φ.2 y y.2⟩
    refine Finite.of_injective F fun φ ψ hφψ => ?_
    have h1 : ∀ y ∈ O, (φ : Q E) y = (ψ : Q E) y := fun y hy =>
      congrArg Subtype.val (congrFun hφψ ⟨y, hy⟩)
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun z => ?_))
    have h2 : ∀ z, ⟪u, z⟫ = 0 → (φ : Q E) z = (ψ : Q E) z := by
      intro z hz
      rw [← sub_eq_zero]
      have h3 : (φ : Q E)⁻¹ ((φ : Q E) z - (ψ : Q E) z) = 0 := by
        refine hspan _ ?_ fun y hy => ?_
        · rw [inner_inv_fix (inv_fix (hH.fix _ φ.2)), inner_sub_right,
            inner_inv_fix (hH.fix _ φ.2), inner_inv_fix (hH.fix _ ψ.2), sub_self]
        · rw [real_inner_comm, Q_inner_left, inv_inv, inner_sub_left, Q_inner, h1 y hy, Q_inner,
            sub_self]
      rw [← Q_apply_inv (φ : Q E) (_ - _), h3, map_zero]
    have h3 : z = P u z + ⟪u, z⟫ • u := by simp [P]
    change (φ : Q E) z = (ψ : Q E) z
    rw [h3, map_add, map_add, map_smul, map_smul, hH.fix _ φ.2, hH.fix _ ψ.2, h2 _ (inner_P hu z)]
  -- the vertices
  set e := Fintype.equivFin O
  set x : Fin (Fintype.card O) → E := fun i => e.symm i with hx
  have hxO : ∀ i, x i ∈ O := fun i => (e.symm i).2
  have hxinj : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have hxsurj : ∀ y ∈ O, ∃ i, x i = y := fun y hy => ⟨e ⟨y, hy⟩, by simp [hx]⟩
  have hact : ∀ φ ∈ H, ∃ σ : Equiv.Perm (Fin (Fintype.card O)), ∀ i, φ (x i) = x (σ i) := by
    intro φ hφ
    choose σ hσ using fun i => hxsurj _ (hOact φ hφ _ (hxO i))
    have hinj : Function.Injective σ := fun i j hij => by
      have h1 := hσ i
      rw [hij, hσ j] at h1
      exact (hxinj ((Q_inv_apply φ (x j)).symm.trans ((congrArg _ h1).trans
        (Q_inv_apply φ (x i))))).symm
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), fun i => (hσ i).symm⟩
  have hsum : ∑ i, x i = 0 := by
    refine hH.fixed_eq_zero (by omega) ?_ fun φ hφ => ?_
    · rw [inner_sum]; exact Finset.sum_eq_zero fun i _ => hOu _ (hxO i)
    · obtain ⟨σ, hσ⟩ := hact φ hφ
      rw [map_sum]
      simp_rw [hσ]
      exact Equiv.sum_comp σ x
  have hspan' : ∀ z, ⟪u, z⟫ = 0 → (∀ i, ⟪x i, z⟫ = 0) → z = 0 := fun z hz h1 =>
    hspan z hz fun y hy => by obtain ⟨i, rfl⟩ := hxsurj y hy; exact h1 i
  have hcard : 4 ≤ Fintype.card O := by
    by_contra hcon
    have h1 : ∃ z : E, z ≠ 0 ∧ ⟪u, z⟫ = 0 ∧ ∀ i, ⟪x i, z⟫ = 0 := by
      let L : E →ₗ[ℝ] ℝ × (Fin (Fintype.card O) → ℝ) :=
        (innerSL ℝ u).toLinearMap.prod (LinearMap.pi fun i => (innerSL ℝ (x i)).toLinearMap)
      have h2 : ¬ Function.Injective L := by
        intro hinj
        -- the last coordinate is determined by the others
        have hpos : 0 < Fintype.card O := Fintype.card_pos_iff.2 ⟨⟨x₀, hx₀O⟩⟩
        set j : Fin (Fintype.card O) := ⟨0, hpos⟩
        let L' : E →ₗ[ℝ] ℝ × ({i // i ≠ j} → ℝ) :=
          (innerSL ℝ u).toLinearMap.prod (LinearMap.pi fun i => (innerSL ℝ (x i.1)).toLinearMap)
        have hL' : Function.Injective L' := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          have i1 : ⟪u, z⟫ = 0 := congrArg Prod.fst hz
          have i2 : ∀ i, i ≠ j → ⟪x i, z⟫ = 0 := fun i hi =>
            congrFun (congrArg Prod.snd hz) ⟨i, hi⟩
          refine hspan' z i1 fun i => ?_
          rcases eq_or_ne i j with hi | hi
          · rw [hi]
            have i3 : ⟪∑ i, x i, z⟫ = 0 := by rw [hsum, inner_zero_left]
            rwa [sum_inner, Finset.sum_eq_single j (fun m _ hm => i2 m hm) (by simp)] at i3
          · exact i2 i hi
        have h3 := LinearMap.finrank_le_finrank_of_injective hL'
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
          Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at h3
        omega
      rw [injective_iff_map_eq_zero] at h2
      push Not at h2
      obtain ⟨z, hz, hz0⟩ := h2
      exact ⟨z, hz0, congrArg Prod.fst hz, fun i => congrFun (congrArg Prod.snd hz) i⟩
    obtain ⟨z, hz0, h2, h3⟩ := h1
    exact hz0 (hspan' z h2 h3)
  refine ⟨hactfin, _, x, s, ⟨fun i => hO1 _ (hxO i), fun i => hOu _ (hxO i),
    fun i j hij => hinner _ (hxO i) _ (hxO j) (hxinj.ne hij), hs1, hsum, by simpa using hcard,
    hspan', hact, fun i j => ?_⟩, fun i => ?_⟩
  · obtain ⟨φ, hφ, h1⟩ := hxO i
    obtain ⟨ψ, hψ, h2⟩ := hxO j
    exact ⟨ψ * φ⁻¹, H.mul_mem hψ (H.inv_mem hφ), by rw [Q_mul, ← h1, Q_inv_apply, h2]⟩
  · obtain ⟨φ, hφ, h1⟩ := hxO i
    exact ⟨φ, hφ, h1.symm⟩

end SymmetricProjections
