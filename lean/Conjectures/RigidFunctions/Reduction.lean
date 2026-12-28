import Conjectures.RigidFunctions.Split

/-!
# Reduction to isometries that preserve the vertical direction
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A linear isometry that fixes the vertical unit vector acts on the horizontal part only. -/
lemma exists_horizontal {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] (D : Sp Z ≃ₗᵢ[ℝ] Sp Z) (hD : D (pt 0 1) = pt 0 1) :
    ∃ ρ : Z ≃ₗᵢ[ℝ] Z, ∀ p, D p = pt (ρ p.fst) p.snd := by
  have hsnd : ∀ p, (D p).snd = p.snd := fun p => by
    have h := D.inner_map_map p (pt 0 1)
    rw [hD, sp_inner, sp_inner] at h
    simpa using h
  have hvert : ∀ z : ℝ, D (pt 0 z) = pt 0 z := fun z => by
    have h : (pt 0 z : Sp Z) = z • pt 0 1 :=
      sp_ext (smul_zero z).symm (by change z = z * 1; ring)
    rw [h, map_smul, hD]
  let ρ₀ : Z →ₗᵢ[ℝ] Z :=
    { toFun := fun x => (D (pt x 0)).fst
      map_add' := fun x y => by
        have h : (pt (x + y) 0 : Sp Z) = pt x 0 + pt y 0 := sp_ext rfl (add_zero _).symm
        rw [h, map_add]; rfl
      map_smul' := fun s x => by
        have h : (pt (s • x) 0 : Sp Z) = s • pt x 0 := sp_ext rfl (mul_zero _).symm
        rw [h, map_smul]; rfl
      norm_map' := fun x => by
        change ‖(D (pt x 0)).fst‖ = ‖x‖
        have h := sp_norm_sq (D (pt x 0))
        rw [D.norm_map, sp_norm_sq, hsnd] at h
        simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)).symm }
  refine ⟨LinearIsometryEquiv.ofSurjective ρ₀ (LinearMap.injective_iff_surjective.1 ρ₀.injective),
    fun p => sp_ext ?_ (hsnd p)⟩
  have h : p = pt p.fst 0 + pt 0 p.snd := sp_ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [h, map_add, hvert]
  exact add_zero _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The factor `c √(1+β²) / √(1+c²β²)` determines `c > 0`. -/
lemma factor_injOn (b : E) : InjOn (fun c : ℝ => c * nu b 1 / nu b c) (Ioi 0) := by
  intro c (hc : 0 < c) d (hd : 0 < d) h
  have h0 := nu_pos b 1
  have h1 := nu_pos b c
  have h2 := nu_pos b d
  have h3 : c * nu b d = d * nu b c := by
    simp only at h
    rw [div_eq_div_iff h1.ne' h2.ne'] at h
    exact mul_right_cancel₀ h0.ne' (by linarith)
  have h4 : c ^ 2 * nu b d ^ 2 = d ^ 2 * nu b c ^ 2 := by rw [← mul_pow, ← mul_pow, h3]
  rw [nu_sq, nu_sq] at h4
  exact (sq_eq_sq₀ hc.le hd.le).1 (by linarith)

/-- An uncountable set mapped into a finite set has an uncountable fibre. -/
lemma exists_uncountable_fibre {α : Type*} {C : Set ℝ} (hC : ¬ C.Countable) {T : Set α}
    (hT : T.Finite) (φ : ℝ → α) (hφ : ∀ c ∈ C, φ c ∈ T) :
    ∃ u, ¬ {c ∈ C | φ c = u}.Countable := by
  by_contra! h
  refine hC ((hT.countable.biUnion fun u _ => h u).mono fun c hc => ?_)
  exact mem_biUnion (hφ c hc) ⟨hc, rfl⟩

/-- **Reduction** (Sections 2–4 of the written proof). Let the graphs of `a c * f (r c • x)` with
`a c * r c = c` be isometric to the graph of `f` for uncountably many `c > 0`. Then `f` is linear
along a subspace `Y`, and for uncountably many of the factors the rescaled restrictions to `Yᗮ`
differ from each other only by isometries of `Yᗮ` and additive constants. -/
theorem reduction {f : E → ℝ} (hf : Continuous f) {C : Set ℝ} (hC : ¬ C.Countable) {a r : ℝ → ℝ}
    (ha : ∀ c ∈ C, 0 < a c) (hr : ∀ c ∈ C, 0 < r c) (har : ∀ c ∈ C, a c * r c = c)
    (he : ∀ c ∈ C, GraphIsometric (fun x => a c * f (r c • x)) f) :
    ∃ (Y : Submodule ℝ E) (b : E), b ∈ Y ∧ (∀ x, ∀ y ∈ Y, f (x + y) = f x + ⟪b, y⟫) ∧
      ∃ C₁ ⊆ C, ¬ C₁.Countable ∧ ∀ c ∈ C₁, ∀ d ∈ C₁, ∃ (ρ : Yᗮ ≃ₗᵢ[ℝ] Yᗮ) (p : Yᗮ) (τ : ℝ),
        ∀ x : Yᗮ, a c * f (r c • (ρ x + p : Yᗮ)) / nu b c = a d * f (r d • (x : E)) / nu b d + τ := by
  obtain ⟨Y, b, hb, hadd, hL⟩ := exists_splitting f hf
  refine ⟨Y, b, hb, hadd, ?_⟩
  have hCpos : ∀ c ∈ C, 0 < c := fun c hc => har c hc ▸ mul_pos (ha c hc) (hr c hc)
  let g : Yᗮ → ℝ := fun x => f x / nu b 1
  have hg : Continuous g := by fun_prop
  let G : ℝ → Yᗮ → ℝ := fun c x => a c * f (r c • (x : E)) / nu b c
  have hG : ∀ c, Continuous (G c) := fun c => by fun_prop
  set K := recCone g hg with hK
  have heK : pt 0 1 ∈ K := vertical_mem_recCone hg
  have hν := nu_pos b 1
  -- the recession cone of `g` is pointed
  have hpt : ∀ u ∈ K, -u ∈ K → u = 0 := by
    intro u hu hu'
    have hline : ∀ s : ℝ, ∀ x : Yᗮ, g (x + s • u.fst) ≤ g x + s * u.snd := by
      intro s x
      rcases le_total 0 s with hs | hs
      · exact hu (pt x (g x)) (le_refl (g x)) s hs
      · have h := hu' (pt x (g x)) (le_refl (g x)) (-s) (neg_nonneg.2 hs)
        rw [neg_smul, smul_neg, neg_neg] at h
        exact h
    have hf' : ∀ s : ℝ, ∀ x : E, f (x + s • (u.fst : E)) ≤ f x + s * (nu b 1 * u.snd) := by
      intro s x
      let x' : Yᗮ := Yᗮ.orthogonalProjectionOnto x
      have hy : x - x' ∈ Y := by
        have := Yᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at this
      have h1 := hadd ((x' : E) + s • (u.fst : E)) _ hy
      have h2 := hadd (x' : E) _ hy
      have h3 : (x' : E) + s • (u.fst : E) + (x - x') = x + s • (u.fst : E) := by abel
      rw [h3] at h1
      rw [add_sub_cancel] at h2
      have h4 : f ((x' : E) + s • (u.fst : E)) / nu b 1 ≤ f x' / nu b 1 + s * u.snd := hline s x'
      rw [div_le_iff₀ hν, add_mul, div_mul_cancel₀ _ hν.ne'] at h4
      rw [h1, h2]
      linarith
    have hmem : ∀ s₀ : ℝ, pt (s₀ • (u.fst : E)) (s₀ * (nu b 1 * u.snd)) ∈ recCone f hf := by
      intro s₀ p hp s hs
      change f (p.fst + s • s₀ • (u.fst : E)) ≤ p.snd + s * (s₀ * (nu b 1 * u.snd))
      have h1 := hf' (s * s₀) p.fst
      have hp' : f p.fst ≤ p.snd := hp
      rw [smul_smul]
      linarith
    have h1 := (hL (pt (u.fst : E) (nu b 1 * u.snd))).1 ⟨by simpa using hmem 1, by
      have h2 := hmem (-1)
      have h3 : (pt ((-1 : ℝ) • (u.fst : E)) (-1 * (nu b 1 * u.snd)) : Sp E) =
          -pt (u.fst : E) (nu b 1 * u.snd) := sp_ext (neg_one_smul ℝ _) (neg_one_mul _)
      rwa [h3] at h2⟩
    have h2 : (u.fst : E) = 0 := by
      have := (Submodule.mem_orthogonal _ _).1 u.fst.2 _ h1.1
      exact inner_self_eq_zero.1 this
    have h3 : nu b 1 * u.snd = 0 := by
      have : nu b 1 * u.snd = ⟪b, (u.fst : E)⟫ := h1.2
      rw [this, h2, inner_zero_right]
    exact sp_ext (Subtype.ext h2) ((mul_eq_zero.1 h3).resolve_left hν.ne')
  -- the isometries between the restricted graphs
  have hB : ∀ c ∈ C, ∃ (B : Sp Yᗮ ≃ₗᵢ[ℝ] Sp Yᗮ) (τ : Sp Yᗮ),
      ∀ q, q ∈ graph g ↔ B q + τ ∈ graph (G c) := fun c hc => by
    have := reduce hf (F := fun x => a c * f (r c • x)) (by fun_prop) hb hadd hL (ha c hc) (hr c hc)
      (fun _ => rfl) (he c hc)
    rwa [har c hc] at this
  choose! B τ hB using hB
  let lam : ℝ → ℝ := fun c => c * nu b 1 / nu b c
  have hlam : ∀ c ∈ C, 0 < lam c := fun c hc =>
    div_pos (mul_pos (hCpos c hc) hν) (nu_pos b c)
  have hscale : ∀ c ∈ C, ∀ u, u ∈ recCone (G c) (hG c) ↔ pt u.fst ((lam c)⁻¹ * u.snd) ∈ K := by
    intro c hc u
    have hνc := nu_pos b c
    have h1 := mem_recCone_scale hg (hG c) (a := a c * nu b 1 / nu b c) (r := r c)
      (div_pos (mul_pos (ha c hc) hν) hνc) (hr c hc) (fun x => by
        change a c * f (r c • (x : E)) / nu b c =
          a c * nu b 1 / nu b c * (f (r c • (x : E)) / nu b 1)
        field_simp) u
    have h2 : a c * nu b 1 / nu b c * r c = lam c := by
      calc _ = (a c * r c) * nu b 1 / nu b c := by ring
        _ = _ := by rw [har c hc]
    rwa [h2] at h1
  -- up to sign they preserve the cone
  have hsign : ∀ c ∈ C, ∃ A : Sp Yᗮ ≃ₗᵢ[ℝ] Sp Yᗮ, (∀ u, u ∈ K ↔ A u ∈ recCone (G c) (hG c)) ∧
      ((B c).symm (pt 0 1) = A.symm (pt 0 1) ∨ (B c).symm (pt 0 1) = -A.symm (pt 0 1)) := by
    intro c hc
    rcases recCone_map hg (hG c) (B c) (τ c) (hB c hc) with h | h
    · exact ⟨B c, h, Or.inl rfl⟩
    · refine ⟨(B c).trans (LinearIsometryEquiv.neg ℝ), fun u => by simpa using h u, Or.inr ?_⟩
      change (B c).symm (pt 0 1) = -(B c).symm (-(pt 0 1))
      rw [map_neg, neg_neg]
  have hprod := cone_product K heK hpt (C := lam '' C)
    (fun h => hC (Set.countable_of_injective_of_countable_image
      ((factor_injOn b).mono fun c hc => hCpos c hc) h))
    (by rintro _ ⟨c, hc, rfl⟩; exact hlam c hc)
    (by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨A, hA, -⟩ := hsign c hc
      exact ⟨A, fun p => by rw [hA, hscale c hc]⟩)
  have hinv : ∀ c ∈ C, ∀ u, u ∈ recCone (G c) (hG c) ↔ u ∈ K := by
    intro c hc u
    rw [hscale c hc, hprod, hprod u]
    refine and_congr Iff.rfl ?_
    exact mul_nonneg_iff_of_pos_left (inv_pos.2 (hlam c hc))
  have hfin := finite_positions K heK hpt hprod
  set S := {u | ∃ A : Sp Yᗮ ≃ₗᵢ[ℝ] Sp Yᗮ, (∀ p, p ∈ K ↔ A p ∈ K) ∧ A (pt 0 1) = u}
  obtain ⟨u, hu⟩ := exists_uncountable_fibre hC (hfin.union (hfin.image fun v => -v))
    (fun c => (B c).symm (pt 0 1)) (fun c hc => by
      obtain ⟨A, hA, h⟩ := hsign c hc
      have hAS : A.symm (pt 0 1) ∈ S := ⟨A.symm, fun p => by
        have := hA (A.symm p)
        rw [A.apply_symm_apply, hinv c hc] at this
        exact this.symm, rfl⟩
      rcases h with h | h
      · left; rw [h]; exact hAS
      · right; exact ⟨_, hAS, h.symm⟩)
  refine ⟨_, fun c hc => hc.1, hu, ?_⟩
  rintro c ⟨hc, hcu⟩ d ⟨hd, hdu⟩
  obtain ⟨ρ, hρ⟩ := exists_horizontal ((B d).symm.trans (B c)) (by
    change B c ((B d).symm (pt 0 1)) = pt 0 1
    rw [show (B d).symm (pt 0 1) = (B c).symm (pt 0 1) from hdu.trans hcu.symm,
      LinearIsometryEquiv.apply_symm_apply])
  set w : Sp Yᗮ := τ c - (B d).symm.trans (B c) (τ d) with hw
  refine ⟨ρ, w.fst, w.snd, fun x => ?_⟩
  have h1 : (B d).symm (pt x (G d x) - τ d) ∈ graph g := by
    rw [hB d hd, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]; rfl
  rw [hB c hc] at h1
  have h2 : B c ((B d).symm (pt x (G d x) - τ d)) + τ c = pt (ρ x) (G d x) + w := by
    have h3 := hρ (pt x (G d x))
    change B c ((B d).symm (pt x (G d x))) = pt (ρ x) (G d x) at h3
    rw [map_sub, map_sub, h3, hw]
    change _ = _ + (τ c - B c ((B d).symm (τ d)))
    abel
  rw [h2] at h1
  exact (h1 : G d x + w.snd = G c (ρ x + w.fst)).symm

end RigidFunctions
