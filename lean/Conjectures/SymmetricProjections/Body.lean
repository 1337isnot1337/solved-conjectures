import Conjectures.SymmetricProjections.Complete
import Conjectures.SymmetricProjections.Support
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Convex bodies with completely symmetric projections

`body_ball` is Theorem 1: if all projections of a convex body to subspaces of a fixed dimension
`j` with `3 ≤ j < n` have a complete symmetry, then the body is a Euclidean ball.
-/

open Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The support function of a set. -/
noncomputable def supp (K : Set E) (x : E) : ℝ := sSup ((fun y => ⟪y, x⟫) '' K)

omit [FiniteDimensional ℝ E] in
lemma exists_supp {K : Set E} (hK : IsCompact K) (hK0 : K.Nonempty) :
    ∃ p : E → E, (∀ x, p x ∈ K) ∧ (∀ x, ⟪p x, x⟫ = supp K x) ∧
      ∀ x, ∀ y ∈ K, ⟪y, x⟫ ≤ supp K x := by
  have h1 : ∀ x, ∃ p ∈ K, ⟪p, x⟫ = supp K x ∧ ∀ y ∈ K, ⟪y, x⟫ ≤ supp K x := by
    intro x
    obtain ⟨p, hp, h2, h3⟩ := hK.exists_sSup_image_eq_and_ge hK0
      (f := fun y => ⟪y, x⟫) (by fun_prop)
    exact ⟨p, hp, h2.symm, fun y hy => (h3 y hy).trans h2.ge⟩
  choose p hp1 hp2 hp3 using h1
  exact ⟨p, hp1, hp2, hp3⟩

/-- A subspace lies in a subspace of any larger dimension. -/
lemma exists_larger (V : Submodule ℝ E) (d : ℕ)
    (hd : Module.finrank ℝ V + d ≤ Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, V ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ V + d := by
  induction d with
  | zero => exact ⟨V, le_rfl, rfl⟩
  | succ d ih =>
    obtain ⟨W, hVW, hW⟩ := ih (by omega)
    obtain ⟨z, hz⟩ : ∃ z, z ∉ W := by
      by_contra! hcon
      have : W = ⊤ := eq_top_iff.2 fun z _ => hcon z
      rw [this, finrank_top] at hW
      omega
    refine ⟨W ⊔ Submodule.span ℝ {z}, hVW.trans le_sup_left, ?_⟩
    have hz0 : z ≠ 0 := fun h => hz (h ▸ W.zero_mem)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {z})
    have h2 : W ⊓ Submodule.span ℝ {z} = ⊥ :=
      (Submodule.disjoint_span_singleton' hz0).2 hz |>.eq_bot
    rw [h2, finrank_bot, finrank_span_singleton hz0] at h1
    omega

/-- Two vectors lie in a common subspace of dimension `k`. -/
lemma exists_common {k : ℕ} (hk : 2 ≤ k) (hkE : k ≤ Module.finrank ℝ E) (x y : E) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ x ∈ W ∧ y ∈ W := by
  classical
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset E)
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  obtain ⟨W, hW, h2⟩ := exists_larger (Submodule.span ℝ ({x, y} : Set E))
    (k - Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E))) (by omega)
  exact ⟨W, by omega, hW (Submodule.subset_span (by simp)), hW (Submodule.subset_span (by simp))⟩

/-- The symmetry of a projection in terms of the support function. -/
lemma supp_symm {K : Set E} (hK : IsCompact K) (hK0 : K.Nonempty) {W : Submodule ℝ E}
    {φ : W ≃ₗᵢ[ℝ] W} {a : W} (h : (fun x => φ x + a) '' proj W K = proj W K) (x : W) :
    supp K (φ x : E) = supp K x + ⟪(a : E), φ x⟫ := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_supp hK hK0
  have hproj : ∀ (y : E) (z : W), ⟪W.orthogonalProjectionOnto y, z⟫ = ⟪y, (z : E)⟫ := fun y z =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z y
  refine le_antisymm ?_ ?_
  · -- the point of `K` in the direction `φ x`
    have h1 : W.orthogonalProjectionOnto (p (φ x)) ∈ (fun x => φ x + a) '' proj W K := by
      rw [h]; exact ⟨_, hp1 _, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, h2⟩ := h1
    rw [← hp2, ← hproj, ← h2]
    simp only
    rw [inner_add_left, φ.inner_map_map, hproj]
    exact add_le_add_left (hp3 x y hy) _
  · have h1 : φ (W.orthogonalProjectionOnto (p x)) + a ∈ proj W K := by
      rw [← h]; exact ⟨_, ⟨_, hp1 _, rfl⟩, rfl⟩
    obtain ⟨y, hy, h2⟩ := h1
    have h3 := hp3 (φ x) y hy
    rw [← hproj, h2, inner_add_left, φ.inner_map_map, hproj, hp2] at h3
    exact h3

/-- The extension of an isometry of `W ∩ u^⊥` to an isometry of `W` that fixes `u`. -/
lemma exists_extension {W P : Submodule ℝ E} {u : W} (hu : ‖u‖ = 1) (hPW : P ≤ W)
    (hP : ∀ x : W, (x : E) ∈ P ↔ ⟪u, x⟫ = 0) (φ : P ≃ₗᵢ[ℝ] P) :
    ∃ ψ : Q W, ψ u = u ∧ ∀ (x : W) (hx : (x : E) ∈ P), (ψ x : E) = φ ⟨x, hx⟩ := by
  have hmem : ∀ x : W, ((SymmetricProjections.P u x : W) : E) ∈ P := fun x =>
    (hP _).2 (inner_P hu x)
  let L : W →ₗ[ℝ] W :=
    { toFun := fun x => ⟨φ ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩, hPW (φ _).2⟩ + ⟪u, x⟫ • u
      map_add' := fun x y => by
        have e : (⟨((SymmetricProjections.P u (x + y) : W) : E), hmem _⟩ : P) =
            ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩ + ⟨((SymmetricProjections.P u y : W) : E), hmem y⟩ :=
          Subtype.ext (congrArg (fun z : W => (z : E)) (P_add u x y))
        rw [Subtype.ext_iff]
        simp only [e, map_add, inner_add_right, add_smul, Submodule.coe_add]
        abel
      map_smul' := fun c x => by
        have e : (⟨((SymmetricProjections.P u (c • x) : W) : E), hmem _⟩ : P) =
            c • ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩ :=
              Subtype.ext (congrArg (fun z : W => (z : E)) (P_smul u c x))
        rw [Subtype.ext_iff]
        simp only [e, map_smul, inner_smul_right, Submodule.coe_add, Submodule.coe_smul,
          RingHom.id_apply, smul_add, mul_smul] }
  have hL : ∀ x : W, L x = ⟨φ ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩, hPW (φ _).2⟩ + ⟪u, x⟫ • u :=
    fun _ => rfl
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    set w : W := ⟨φ ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩, hPW (φ _).2⟩ with hw
    have h1 : ⟪u, w⟫ = 0 := (hP w).1 (φ _).2
    have h2 : ‖w‖ = ‖SymmetricProjections.P u x‖ := φ.norm_map ⟨((SymmetricProjections.P u x : W) : E), hmem x⟩
    have h3 : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hLw : L x = w + ⟪u, x⟫ • u := rfl
      rw [hLw, norm_add_sq_real, inner_smul_right, real_inner_comm u w, h1, h2, P_norm_sq hu, norm_smul,
        hu, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  refine ⟨ofIso (LinearIsometry.toLinearIsometryEquiv ⟨L, hnorm⟩ rfl), ?_, fun x hx => ?_⟩
  · rw [ofIso_apply]
    change L u = u
    have e0 : SymmetricProjections.P u u = 0 := by simp [SymmetricProjections.P, hu]
    have e : (⟨((SymmetricProjections.P u u : W) : E), hmem u⟩ : P) = 0 :=
      Subtype.ext (congrArg (fun z : W => (z : E)) e0)
    rw [hL, Subtype.ext_iff]
    simp only [e, map_zero]
    simp [hu]
  · rw [ofIso_apply]
    change ((L x : W) : E) = _
    have h1 := (hP x).1 hx
    have e : (⟨((SymmetricProjections.P u x : W) : E), hmem x⟩ : P) = ⟨x, hx⟩ :=
      Subtype.ext (congrArg (fun z : W => (z : E)) (P_of_orth h1))
    rw [hL, h1, zero_smul, add_zero, e]

/-- The support function on a subspace of dimension `j + 1`. -/
lemma supp_on_subspace {j : ℕ} (hj : 3 ≤ j) {K : Set E} (hK : IsCompact K) (hK0 : K.Nonempty)
    (h : ∀ P : Submodule ℝ E, Module.finrank ℝ P = j → CompleteSymmetry (proj P K))
    (W : Submodule ℝ E) (hW : Module.finrank ℝ W = j + 1) :
    ∃ (r : ℝ) (b : W), 0 ≤ r ∧ ∀ x : W, supp K x = r * ‖x‖ + ⟪b, x⟫ := by
  borelize ↥W
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_supp hK hK0
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hproj : ∀ (y : E) (z : W), ⟪W.orthogonalProjectionOnto y, z⟫ = ⟪y, (z : E)⟫ := fun y z =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z y
  refine Supp.ball (by omega) (h := fun x : W => supp K x)
    (p := fun x : W => W.orthogonalProjectionOnto (p x)) (M := M)
    ⟨fun x y => by rw [hproj]; exact hp3 _ _ (hp1 _), fun x => by rw [hproj]; exact hp2 _,
      fun x => (W.norm_orthogonalProjectionOnto_apply_le _).trans (hM _ (hp1 _))⟩ fun u hu => ?_
  -- the hyperplane `u^⊥` in `W`
  set P : Submodule ℝ E := (Submodule.span ℝ {u})ᗮ.map W.subtype with hPdef
  have hPmem : ∀ x : W, (x : E) ∈ P ↔ ⟪u, x⟫ = 0 := by
    intro x
    rw [hPdef, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, h1⟩
      rw [← Subtype.ext h1]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy
    · exact fun h1 => ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.2 h1, rfl⟩
  have hPW : P ≤ W := Submodule.map_subtype_le W _
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  have hPdim : Module.finrank ℝ P = j := by
    have h1 := (Submodule.span ℝ {u}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0, hW] at h1
    rw [hPdef, ← (Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq]
    omega
  obtain ⟨G, hG, hGK⟩ := h P hPdim
  have hGirr := hG.irreducible
  let H : Subgroup (Q W) :=
    { carrier := {ψ | ψ u = u ∧ ∃ φ ∈ G, ∀ (x : W) (hx : (x : E) ∈ P), (ψ x : E) = φ ⟨x, hx⟩}
      one_mem' := ⟨Q_one u, 1, G.one_mem, fun x hx => by rw [Q_one]; rfl⟩
      mul_mem' := by
        rintro ψ₁ ψ₂ ⟨h1, φ₁, hφ₁, h2⟩ ⟨h3, φ₂, hφ₂, h4⟩
        refine ⟨by rw [Q_mul, h3, h1], φ₁ * φ₂, G.mul_mem hφ₁ hφ₂, fun x hx => ?_⟩
        have h5 : (ψ₂ x : E) ∈ P := by rw [h4 x hx]; exact (φ₂ _).2
        rw [Q_mul, h2 _ h5]
        exact congrArg (fun z => ((φ₁ z : P) : E)) (Subtype.ext (h4 x hx))
      inv_mem' := by
        rintro ψ ⟨h1, φ, hφ, h2⟩
        refine ⟨inv_fix h1, φ⁻¹, G.inv_mem hφ, fun x hx => ?_⟩
        have h3 : (ψ⁻¹ x : W) = ⟨φ⁻¹ ⟨x, hx⟩, hPW (φ⁻¹ _).2⟩ := by
          have h4 : ψ ⟨φ⁻¹ ⟨x, hx⟩, hPW (φ⁻¹ _).2⟩ = x := Subtype.ext (by
            rw [h2 _ (φ⁻¹ _).2]
            exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hx⟩))
          conv_lhs => rw [← h4]
          rw [Q_inv_apply]
        rw [h3] }
  refine ⟨H, ⟨fun ψ hψ => hψ.1, fun V hVu hV => ?_⟩, ?_⟩
  · -- the group is irreducible on `u^⊥`
    let V' : Submodule ℝ P := (V.map W.subtype).comap P.subtype
    have hV' : ∀ (x : W) (hx : (x : E) ∈ P), (⟨x, hx⟩ : P) ∈ V' ↔ x ∈ V := by
      intro x hx
      change (x : E) ∈ V.map W.subtype ↔ _
      rw [Submodule.mem_map]
      exact ⟨by rintro ⟨y, hy, h1⟩; rwa [← Subtype.ext h1], fun h1 => ⟨x, h1, rfl⟩⟩
    rcases hGirr V' (fun φ hφ x hx => by
      obtain ⟨ψ, h1, h2⟩ := exists_extension hu hPW hPmem φ
      have hxV : (⟨x, hPW x.2⟩ : W) ∈ V := (hV' ⟨x, hPW x.2⟩ x.2).1 hx
      have h3 := hV ψ ⟨h1, φ, hφ, h2⟩ _ hxV
      have h4 := h2 ⟨x, hPW x.2⟩ x.2
      refine (hV' ⟨φ x, hPW (φ x).2⟩ (φ x).2).2 ?_
      convert h3 using 1
      exact Subtype.ext h4.symm) with h1 | h1
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxP := (hPmem x).2 (hVu x hx)
      have h2 := (hV' x hxP).2 hx
      rw [h1, Submodule.mem_bot] at h2
      exact Subtype.ext (congrArg (fun z : P => (z : E)) h2)
    · right
      intro x hx
      have hxP := (hPmem x).2 hx
      exact (hV' x hxP).1 (h1 ▸ Submodule.mem_top)
  · -- the symmetry of the support function
    rintro ψ ⟨h1, φ, hφ, h2⟩
    obtain ⟨a, ha⟩ := hGK φ hφ
    refine ⟨⟨φ.symm a, hPW (φ.symm a).2⟩, fun x hx => ?_⟩
    have hxP := (hPmem x).2 hx
    rw [h2 x hxP, supp_symm hK hK0 ha]
    congr 1
    have h3 := φ.inner_map_map (φ.symm a) ⟨x, hxP⟩
    rw [φ.apply_symm_apply] at h3
    exact h3

/-- A compact convex set is determined by its support function. -/
lemma mem_iff_supp {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : K.Nonempty) (z : E) :
    z ∈ K ↔ ∀ x, ⟪z, x⟫ ≤ supp K x := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_supp hK hK0
  refine ⟨fun hz x => hp3 x z hz, fun hz => ?_⟩
  by_contra hzK
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point hKc hK.isClosed hzK
  set x := (InnerProductSpace.toDual ℝ E).symm f with hx
  have hf : ∀ y, f y = ⟪y, x⟫ := fun y => by
    rw [real_inner_comm, hx, InnerProductSpace.toDual_symm_apply]
  have h3 := h1 _ (hp1 x)
  rw [hf, hp2] at h3
  rw [hf] at h2
  exact absurd (hz x) (not_le.2 (h3.trans h2))

/-- A compact convex set is a ball if its support function is that of a ball. -/
lemma eq_closedBall {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hK0 : K.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) {b : E} (h : ∀ x, supp K x = r * ‖x‖ + ⟪b, x⟫) : K = Metric.closedBall b r := by
  ext z
  rw [mem_closedBall_iff_norm, mem_iff_supp hK hKc hK0]
  constructor
  · intro hz
    have h1 := hz (z - b)
    rw [h] at h1
    have h2 : ‖z - b‖ * ‖z - b‖ ≤ r * ‖z - b‖ := by
      rw [← real_inner_self_eq_norm_mul_norm, inner_sub_left]; linarith
    rcases (norm_nonneg (z - b)).eq_or_lt with h4 | h4
    · rw [← h4]; exact hr
    · exact le_of_mul_le_mul_right h2 h4
  · intro hz x
    have h4 := (real_inner_le_norm (z - b) x).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg x))
    rw [inner_sub_left] at h4
    rw [h]; linarith

/-- **Theorem 1.** Let `3 ≤ j < dim E` and let `K` be a convex body in `E`. If the projections of
`K` to all `j`-dimensional subspaces have a complete symmetry, then `K` is a Euclidean ball. -/
theorem body_ball {j : ℕ} (hj : 3 ≤ j) (hjE : j < Module.finrank ℝ E) (K : ConvexBody E)
    (h : ∀ P : Submodule ℝ E, Module.finrank ℝ P = j → CompleteSymmetry (proj P (K : Set E))) :
    ∃ (b : E) (r : ℝ), 0 ≤ r ∧ (K : Set E) = Metric.closedBall b r := by
  have hK := K.isCompact
  have hK0 := K.nonempty
  choose! R B hR hRB using supp_on_subspace hj hK hK0 h
  have hw : ∀ W : Submodule ℝ E, Module.finrank ℝ W = j + 1 → ∀ x ∈ W,
      supp (K : Set E) x + supp (K : Set E) (-x) = 2 * R W * ‖x‖ := by
    intro W hW x hx
    have h1 := hRB W hW ⟨x, hx⟩
    have h2 := hRB W hW (-⟨x, hx⟩)
    rw [inner_neg_right, norm_neg] at h2
    have e1 : supp (K : Set E) (((-⟨x, hx⟩ : W) : W) : E) = supp (K : Set E) (-x) := rfl
    have e2 : ‖(⟨x, hx⟩ : W)‖ = ‖x‖ := rfl
    rw [e1, e2] at h2
    rw [e2] at h1
    simp only at h1
    linarith
  -- the radius does not depend on the subspace
  obtain ⟨W₀, hW₀, -⟩ := exists_common (k := j + 1) (by omega) (by omega) (0 : E) 0
  have hconst : ∀ W : Submodule ℝ E, Module.finrank ℝ W = j + 1 → R W = R W₀ := by
    have ex : ∀ W : Submodule ℝ E, Module.finrank ℝ W = j + 1 → ∃ x ∈ W, x ≠ 0 := by
      intro W hW
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
      rw [h0, finrank_bot] at hW; omega
    have key : ∀ W W' : Submodule ℝ E, Module.finrank ℝ W = j + 1 → Module.finrank ℝ W' = j + 1 → ∀ x ∈ W, x ∈ W' →
        x ≠ 0 → R W = R W' := by
      intro W W' hW hW' x hx hx' hx0
      have h1 := (hw W hW x hx).symm.trans (hw W' hW' x hx')
      have h2 := mul_right_cancel₀ (norm_ne_zero_iff.2 hx0) h1
      linarith
    intro W hW
    obtain ⟨x, hx, hx0⟩ := ex W hW
    obtain ⟨y, hy, hy0⟩ := ex W₀ hW₀
    obtain ⟨W', hW', hx', hy'⟩ := exists_common (k := j + 1) (by omega) (by omega) x y
    exact (key W W' hW hW' x hx hx' hx0).trans (key W' W₀ hW' hW₀ y hy' hy hy0)
  set r := R W₀
  -- the rest of the support function is linear
  have hlin : ∀ W : Submodule ℝ E, Module.finrank ℝ W = j + 1 → ∀ x (hx : x ∈ W),
      supp (K : Set E) x - r * ‖x‖ = ⟪B W, ⟨x, hx⟩⟫ := by
    intro W hW x hx
    have h1 : supp (K : Set E) x = R W * ‖x‖ + ⟪B W, ⟨x, hx⟩⟫ := hRB W hW ⟨x, hx⟩
    rw [h1, hconst W hW]; ring
  let β : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => supp (K : Set E) x - r * ‖x‖
      map_add' := fun x y => by
        obtain ⟨W, hW, hx, hy⟩ := exists_common (k := j + 1) (by omega) (by omega) x y
        rw [hlin W hW x hx, hlin W hW y hy, hlin W hW _ (W.add_mem hx hy), ← inner_add_right]
        rfl
      map_smul' := fun c x => by
        obtain ⟨W, hW, hx, -⟩ := exists_common (k := j + 1) (by omega) (by omega) x x
        rw [hlin W hW x hx, hlin W hW _ (W.smul_mem c hx), RingHom.id_apply, smul_eq_mul,
          ← inner_smul_right]
        rfl }
  refine ⟨(InnerProductSpace.toDual ℝ E).symm β.toContinuousLinearMap, r, hR W₀ hW₀,
    eq_closedBall hK K.convex hK0 (hR W₀ hW₀) fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change _ = r * ‖x‖ + (supp (K : Set E) x - r * ‖x‖)
  ring

end SymmetricProjections
