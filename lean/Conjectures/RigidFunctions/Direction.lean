import Conjectures.RigidFunctions.Cone
import Conjectures.RigidFunctions.Graph

/-!
# The vertical direction has finitely many positions
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma sp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : Sp E) :
    ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + p.snd * q.snd := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

/-- The dual of a pointed closed convex cone has interior points. -/
lemma interior_innerDual_nonempty (K : ProperCone ℝ (Sp Z)) (hK : ∀ u ∈ K, -u ∈ K → u = 0) :
    (interior (ProperCone.innerDual (K : Set (Sp Z)) : Set (Sp Z))).Nonempty := by
  set M := ProperCone.innerDual (K : Set (Sp Z))
  have hconv : Convex ℝ (M : Set (Sp Z)) := by
    intro p hp q hq a b ha hb _
    exact M.add_mem (M.smul_mem hp ha) (M.smul_mem hq hb)
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  have h0 : (0 : Sp Z) ∈ (M : Set (Sp Z)) := M.zero_mem
  have hspan : Submodule.span ℝ (M : Set (Sp Z)) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h1 : ∀ v ∈ M, ⟪v, w⟫ = 0 := fun v hv =>
      (Submodule.mem_orthogonal _ _).1 hw v (Submodule.subset_span hv)
    refine hK w ?_ ?_
    · rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
      exact fun v hv => (h1 v hv).ge
    · rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
      intro v hv
      rw [inner_neg_right, h1 v hv, neg_zero]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, h0⟩, eq_top_iff, ← hspan,
    vectorSpan_eq_span_vsub_set_right ℝ h0]
  simp

/-- **Proposition 3.** A pointed closed convex cone `K` that contains the vertical unit vector and
is congruent to its vertical stretch by `c` for uncountably many `c > 0` is a product
`P × [0, ∞)`. -/
theorem cone_product (K : ProperCone ℝ (Sp Z)) (he : pt 0 1 ∈ K) (hK : ∀ u ∈ K, -u ∈ K → u = 0)
    {C : Set ℝ} (hC : ¬ C.Countable) (hCpos : ∀ c ∈ C, 0 < c)
    (h : ∀ c ∈ C, ∃ A : Sp Z ≃ₗᵢ[ℝ] Sp Z, ∀ p, p ∈ K ↔ pt (A p).fst (c⁻¹ * (A p).snd) ∈ K) (p : Sp Z) :
    p ∈ K ↔ pt p.fst 0 ∈ K ∧ 0 ≤ p.snd := by
  set M := ProperCone.innerDual (K : Set (Sp Z)) with hM
  have hKM : ∀ p, p ∈ K ↔ ∀ v ∈ M, 0 ≤ ⟪v, p⟫ := fun p => by
    conv_lhs => rw [← ProperCone.innerDual_innerDual K]
    exact ProperCone.mem_innerDual
  obtain ⟨h1, h2⟩ := cone_vertical M (fun v hv => by
      have := ProperCone.mem_innerDual.1 hv he
      rw [sp_inner] at this
      simpa using this) (interior_innerDual_nonempty K hK) hC hCpos (fun c hc => by
    obtain ⟨A, hA⟩ := h c hc
    refine ⟨A.symm, fun v => ?_⟩
    have hc0 := (hCpos c hc).ne'
    rw [hM, ProperCone.mem_innerDual, ProperCone.mem_innerDual]
    constructor
    · intro hv p hp
      have h3 := hv ((hA p).1 hp)
      rw [← A.inner_map_map, A.apply_symm_apply]
      rw [sp_inner] at h3 ⊢
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h3
      convert h3 using 2
      field_simp
    · intro hv q hq
      have h4 : A.symm (pt q.fst (c * q.snd)) ∈ K := by
        rw [hA, A.apply_symm_apply]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
        exact hq
      have h3 := hv h4
      rw [A.symm.inner_map_map, sp_inner] at h3
      rw [sp_inner]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h3 ⊢
      convert h3 using 2
      ring)
  constructor
  · intro hp
    refine ⟨(hKM _).2 fun v hv => ?_, ?_⟩
    · have := (hKM p).1 hp _ (h2 v hv)
      rw [sp_inner] at this ⊢
      simpa using this
    · have := (hKM p).1 hp _ h1
      rw [sp_inner] at this
      simpa using this
  · rintro ⟨h3, h4⟩
    have h5 : p = pt p.fst 0 + p.snd • pt 0 1 := by
      refine sp_ext ?_ ?_
      · change p.fst = p.fst + p.snd • (0 : Z)
        rw [smul_zero, add_zero]
      · change p.snd = 0 + p.snd * 1
        ring
    rw [h5]
    exact K.add_mem h3 (K.smul_mem he h4)

/-- **Lemma 4.** The linear isometries that preserve a pointed cone `P × [0, ∞)` move the vertical
unit vector to finitely many positions. -/
theorem finite_positions (K : ProperCone ℝ (Sp Z)) (he : pt 0 1 ∈ K)
    (hK : ∀ u ∈ K, -u ∈ K → u = 0) (hprod : ∀ p, p ∈ K ↔ pt p.fst 0 ∈ K ∧ 0 ≤ p.snd) :
    {u | ∃ A : Sp Z ≃ₗᵢ[ℝ] Sp Z, (∀ p, p ∈ K ↔ A p ∈ K) ∧ A (pt 0 1) = u}.Finite := by
  set e : Sp Z := pt 0 1 with he'
  have hen : ‖e‖ = 1 := by
    have h := sp_norm_sq e
    simp only [he', WithLp.toLp_fst, WithLp.toLp_snd, norm_zero] at h
    nlinarith [norm_nonneg e]
  -- one isometry either fixes `e` or maps it to an orthogonal vector
  have key : ∀ A : Sp Z ≃ₗᵢ[ℝ] Sp Z, (∀ p, p ∈ K ↔ A p ∈ K) → A e ≠ e → ⟪A e, e⟫ = 0 := by
    intro A hA hne
    set u := A e with hu
    have huK : u ∈ K := (hA e).1 he
    obtain ⟨h1, h2⟩ := (hprod u).1 huK
    have hue : ⟪u, e⟫ = u.snd := by rw [sp_inner]; simp [he']
    rw [hue]
    by_contra ht
    have hsum : u = pt u.fst 0 + u.snd • e := by
      refine sp_ext ?_ ?_
      · change u.fst = u.fst + u.snd • (0 : Z)
        rw [smul_zero, add_zero]
      · change u.snd = 0 + u.snd * 1
        ring
    set a := A.symm (pt u.fst 0) with ha
    set b := A.symm (u.snd • e) with hb
    have haK : a ∈ K := by rw [hA, ha, A.apply_symm_apply]; exact h1
    have hbK : b ∈ K := by rw [hA, hb, A.apply_symm_apply]; exact K.smul_mem he h2
    have hab : a + b = e := by rw [ha, hb, ← map_add, ← hsum, hu, A.symm_apply_apply]
    have hfst : b.fst = -a.fst := by
      have : a.fst + b.fst = (0 : Z) := congrArg WithLp.fst hab
      exact (neg_eq_of_add_eq_zero_right this).symm
    have ha0 : a.fst = 0 := by
      have h3 := hK (pt a.fst 0) ((hprod a).1 haK).1 (by
        have h4 := ((hprod b).1 hbK).1
        rw [hfst] at h4
        have h5 : -(pt a.fst 0 : Sp Z) = pt (-a.fst) 0 := sp_ext rfl neg_zero
        rwa [h5])
      exact congrArg WithLp.fst h3
    have ha1 : a = a.snd • e := by
      refine sp_ext ?_ ?_
      · change a.fst = a.snd • (0 : Z)
        rw [smul_zero, ha0]
      · change a.snd = a.snd * 1
        ring
    have h6 : pt u.fst 0 = a.snd • u := by
      rw [hu, ← map_smul, ← ha1, ha, A.apply_symm_apply]
    have h7 : (0 : ℝ) = a.snd * u.snd := congrArg WithLp.snd h6
    have h8 : a.snd = 0 := by
      rcases mul_eq_zero.1 h7.symm with h | h
      · exact h
      · exact absurd h ht
    rw [h8, zero_smul] at h6
    have h9 : u = u.snd • e := by conv_lhs => rw [hsum, h6, zero_add]
    have h10 : ‖u‖ = 1 := by rw [hu, A.norm_map, hen]
    rw [h9, norm_smul, hen, mul_one, Real.norm_of_nonneg h2] at h10
    exact hne (by rw [h9, h10, one_smul])
  set S := {u | ∃ A : Sp Z ≃ₗᵢ[ℝ] Sp Z, (∀ p, p ∈ K ↔ A p ∈ K) ∧ A e = u}
  have horth : Orthonormal ℝ (fun u : S => (u : Sp Z)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, A, -, rfl⟩; rw [A.norm_map, hen]
    · rintro ⟨_, A, hA, rfl⟩ ⟨_, B, hB, rfl⟩ hne
      have h1 := key (A.trans B.symm) (fun p => by
        rw [hA p, hB ((A.trans B.symm) p)]; simp) (fun h => hne (Subtype.ext (by
          have := congrArg B h
          simpa using this)))
      rw [← B.inner_map_map] at h1
      simpa using h1
  have := horth.linearIndependent.finite
  exact Set.toFinite S

end RigidFunctions
