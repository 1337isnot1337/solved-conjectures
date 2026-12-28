import Conjectures.RigidFunctions.Direction
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Splitting off the lines in the recession cone
-/

open Filter Topology Set
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The recession cone of the epigraph of `x ↦ a f (r x)`. -/
lemma mem_recCone_scale {f F : E → ℝ} (hf : Continuous f) (hF : Continuous F) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (h : ∀ x, F x = a * f (r • x)) (u : Sp E) :
    u ∈ recCone F hF ↔ pt u.fst ((a * r)⁻¹ * u.snd) ∈ recCone f hf := by
  have hepi : ∀ p : Sp E, p ∈ epi F ↔ pt (r • p.fst) (a⁻¹ * p.snd) ∈ epi f := fun p => by
    change F p.fst ≤ p.snd ↔ f (r • p.fst) ≤ a⁻¹ * p.snd
    rw [h, ← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]
  have hshift : ∀ (p : Sp E) (s : ℝ), pt (r • (p + s • u).fst) (a⁻¹ * (p + s • u).snd) =
      pt (r • p.fst) (a⁻¹ * p.snd) + (s * r) • pt u.fst ((a * r)⁻¹ * u.snd) := fun p s => by
    refine sp_ext ?_ ?_
    · change r • (p.fst + s • u.fst) = r • p.fst + (s * r) • u.fst
      rw [smul_add, smul_smul, mul_comm r s]
    · change a⁻¹ * (p.snd + s * u.snd) = a⁻¹ * p.snd + (s * r) * ((a * r)⁻¹ * u.snd)
      field_simp
  constructor
  · intro hu q hq s hs
    have hq' : pt (r⁻¹ • q.fst) (a * q.snd) ∈ epi F := by
      rw [hepi]
      convert hq using 1
      refine sp_ext ?_ ?_
      · change r • r⁻¹ • q.fst = q.fst
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      · change a⁻¹ * (a * q.snd) = q.snd
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have h1 := (hepi _).1 (hu _ hq' (s * r⁻¹) (by positivity))
    rw [hshift] at h1
    convert h1 using 1
    refine sp_ext ?_ ?_
    · change q.fst + s • u.fst = r • r⁻¹ • q.fst + (s * r⁻¹ * r) • u.fst
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    · change q.snd + s * ((a * r)⁻¹ * u.snd) =
        a⁻¹ * (a * q.snd) + (s * r⁻¹ * r) * ((a * r)⁻¹ * u.snd)
      field_simp
  · intro hu p hp s hs
    rw [hepi, hshift]
    exact hu _ ((hepi p).1 hp) _ (by positivity)

variable [FiniteDimensional ℝ E]

/-- The lines in the recession cone: `f` is linear along a subspace `Y`, and all lines in the
recession cone come from `Y`. -/
theorem exists_splitting (f : E → ℝ) (hf : Continuous f) :
    ∃ (Y : Submodule ℝ E) (b : E), b ∈ Y ∧ (∀ x, ∀ y ∈ Y, f (x + y) = f x + ⟪b, y⟫) ∧
      ∀ u, (u ∈ recCone f hf ∧ -u ∈ recCone f hf) ↔ u.fst ∈ Y ∧ u.snd = ⟪b, u.fst⟫ := by
  let L : Submodule ℝ (Sp E) :=
    { carrier := {u | u ∈ recCone f hf ∧ -u ∈ recCone f hf}
      add_mem' := fun {u v} hu hv => ⟨(recCone f hf).add_mem hu.1 hv.1, by
        rw [neg_add]; exact (recCone f hf).add_mem hu.2 hv.2⟩
      zero_mem' := ⟨(recCone f hf).zero_mem, by rw [neg_zero]; exact (recCone f hf).zero_mem⟩
      smul_mem' := fun s u hu => by
        rcases le_total 0 s with hs | hs
        · exact ⟨(recCone f hf).smul_mem hu.1 hs, by
            rw [← smul_neg]; exact (recCone f hf).smul_mem hu.2 hs⟩
        · refine ⟨?_, ?_⟩
          · have := (recCone f hf).smul_mem hu.2 (neg_nonneg.2 hs)
            rwa [smul_neg, neg_smul, neg_neg] at this
          · have := (recCone f hf).smul_mem hu.1 (neg_nonneg.2 hs)
            rwa [neg_smul] at this }
  have hLf : ∀ u ∈ L, ∀ x, f (x + u.fst) = f x + u.snd := by
    intro u hu x
    have h1 := hu.1 (pt x (f x)) (le_refl (f x)) 1 zero_le_one
    have h2 := hu.2 (pt (x + u.fst) (f (x + u.fst))) (le_refl (f (x + u.fst))) 1 zero_le_one
    rw [one_smul] at h1 h2
    change f (x + u.fst) ≤ f x + u.snd at h1
    change f (x + u.fst + -u.fst) ≤ f (x + u.fst) + -u.snd at h2
    rw [add_neg_cancel_right] at h2
    linarith
  set e : Sp E := pt 0 1 with he
  set l : Sp E := L.starProjection e with hl
  have hlL : l ∈ L := L.starProjection_apply_mem e
  have horth : ∀ u ∈ L, ⟪u, e - l⟫ = 0 := fun u hu =>
    (Submodule.mem_orthogonal _ _).1 (L.sub_starProjection_mem_orthogonal e) u hu
  set t := 1 - l.snd with ht
  have h1 : ∀ u ∈ L, t * u.snd = ⟪l.fst, u.fst⟫ := fun u hu => by
    have := horth u hu
    rw [sp_inner] at this
    change ⟪u.fst, 0 - l.fst⟫ + u.snd * (1 - l.snd) = 0 at this
    rw [zero_sub, inner_neg_right, real_inner_comm] at this
    rw [ht]; linarith
  have ht0 : t ≠ 0 := by
    intro h0
    have h2 := h1 l hlL
    rw [h0, zero_mul] at h2
    have h3 : l.fst = 0 := inner_self_eq_zero.1 h2.symm
    have h4 := hLf l hlL 0
    rw [h3, add_zero] at h4
    rw [h0] at ht
    linarith
  have hsnd : ∀ u ∈ L, u.snd = ⟪t⁻¹ • l.fst, u.fst⟫ := fun u hu => by
    rw [real_inner_smul_left, ← h1 u hu, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  let π : Sp E →ₗ[ℝ] E :=
    { toFun := fun p => p.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨L.map π, t⁻¹ • l.fst, Submodule.smul_mem _ _ ⟨l, hlL, rfl⟩, ?_, fun u => ⟨?_, ?_⟩⟩
  · rintro x _ ⟨u, hu, rfl⟩
    exact (hLf u hu x).trans (by rw [hsnd u hu]; rfl)
  · exact fun hu => ⟨⟨u, hu, rfl⟩, hsnd u hu⟩
  · rintro ⟨⟨v, hv, hvu⟩, h2⟩
    have hvu' : v.fst = u.fst := hvu
    have : u = v := sp_ext hvu'.symm (by rw [h2, hsnd v hv, hvu'])
    rw [this]; exact hv

/-- The length factor `√(1 + c² ‖b‖²)`. -/
noncomputable def nu (b : E) (c : ℝ) : ℝ := √(1 + c ^ 2 * ‖b‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma nu_pos (b : E) (c : ℝ) : 0 < nu b c := Real.sqrt_pos.2 (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma nu_sq (b : E) (c : ℝ) : nu b c ^ 2 = 1 + c ^ 2 * ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- The isometric embedding of `Yᗮ × ℝ` as the orthogonal complement of the lines
`{(y, c ⟨b, y⟩) | y ∈ Y}`. -/
noncomputable def embJ (Y : Submodule ℝ E) (b : E) (c : ℝ) : Sp Yᗮ →ₗ[ℝ] Sp E where
  toFun q := pt ((q.fst : E) - (q.snd * (c / nu b c)) • b) (q.snd / nu b c)
  map_add' p q := by
    refine sp_ext ?_ ?_
    · change (p.fst : E) + q.fst - ((p.snd + q.snd) * (c / nu b c)) • b =
        ((p.fst : E) - (p.snd * (c / nu b c)) • b) + ((q.fst : E) - (q.snd * (c / nu b c)) • b)
      module
    · change (p.snd + q.snd) / nu b c = p.snd / nu b c + q.snd / nu b c
      ring
  map_smul' s p := by
    refine sp_ext ?_ ?_
    · change s • (p.fst : E) - ((s * p.snd) * (c / nu b c)) • b =
        s • ((p.fst : E) - (p.snd * (c / nu b c)) • b)
      module
    · change s * p.snd / nu b c = s * (p.snd / nu b c)
      ring

/-- The orthogonal projection along the lines `{(y, c ⟨b, y⟩) | y ∈ Y}`, in the coordinates of
`embJ`. -/
noncomputable def projP (Y : Submodule ℝ E) (b : E) (c : ℝ) : Sp E →ₗ[ℝ] Sp Yᗮ where
  toFun p := pt (Yᗮ.orthogonalProjectionOnto p.fst) ((p.snd - c * ⟪b, p.fst⟫) / nu b c)
  map_add' p q := by
    refine sp_ext (map_add _ _ _) ?_
    change (p.snd + q.snd - c * ⟪b, p.fst + q.fst⟫) / nu b c =
      (p.snd - c * ⟪b, p.fst⟫) / nu b c + (q.snd - c * ⟪b, q.fst⟫) / nu b c
    rw [inner_add_right]; ring
  map_smul' s p := by
    refine sp_ext (map_smul _ _ _) ?_
    change (s * p.snd - c * ⟪b, s • p.fst⟫) / nu b c = s * ((p.snd - c * ⟪b, p.fst⟫) / nu b c)
    rw [real_inner_smul_right]; ring

lemma projP_embJ {Y : Submodule ℝ E} {b : E} (hb : b ∈ Y) (c : ℝ) (q : Sp Yᗮ) :
    projP Y b c (embJ Y b c q) = q := by
  have h1 : ⟪b, (q.fst : E)⟫ = 0 := (Submodule.mem_orthogonal _ _).1 q.fst.2 b hb
  have hν := nu_pos b c
  have hν2 := nu_sq b c
  refine sp_ext ?_ ?_
  · change Yᗮ.orthogonalProjectionOnto ((q.fst : E) - (q.snd * (c / nu b c)) • b) = q.fst
    rw [map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hb, smul_zero, sub_zero]
  · change (q.snd / nu b c - c * ⟪b, (q.fst : E) - (q.snd * (c / nu b c)) • b⟫) / nu b c = q.snd
    rw [inner_sub_right, real_inner_smul_right, h1, real_inner_self_eq_norm_sq]
    field_simp
    linear_combination (-q.snd) * hν2

omit [FiniteDimensional ℝ E] in
lemma norm_embJ {Y : Submodule ℝ E} {b : E} (hb : b ∈ Y) (c : ℝ) (q : Sp Yᗮ) :
    ‖embJ Y b c q‖ = ‖q‖ := by
  have h1 : ⟪(q.fst : E), b⟫ = 0 := (Submodule.mem_orthogonal' _ _).1 q.fst.2 b hb
  have hν := nu_pos b c
  have hν2 := nu_sq b c
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sp_norm_sq, sp_norm_sq]
  change ‖(q.fst : E) - (q.snd * (c / nu b c)) • b‖ ^ 2 + (q.snd / nu b c) ^ 2 =
    ‖(q.fst : E)‖ ^ 2 + q.snd ^ 2
  rw [norm_sub_sq_real, real_inner_smul_right, h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  linear_combination (-q.snd ^ 2) * hν2

/-- `embJ` is onto the orthogonal complement of the lines. -/
lemma embJ_projP {Y : Submodule ℝ E} {b : E} (hb : b ∈ Y) (c : ℝ) (w : Sp E)
    (hw : ∀ y ∈ Y, ⟪y, w.fst⟫ + c * ⟪b, y⟫ * w.snd = 0) : embJ Y b c (projP Y b c w) = w := by
  have hν := nu_pos b c
  have hν2 := nu_sq b c
  have h1 : w.fst + (c * w.snd) • b ∈ Yᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [inner_add_right, real_inner_smul_right, real_inner_comm b y]
    linarith [hw y hy]
  have h2 : (Yᗮ.orthogonalProjectionOnto w.fst : E) = w.fst + (c * w.snd) • b := by
    have h3 : Yᗮ.orthogonalProjectionOnto (w.fst + (c * w.snd) • b) =
        (⟨_, h1⟩ : Yᗮ) := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, h1⟩ : Yᗮ)
    rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hb, smul_zero,
      add_zero] at h3
    rw [h3]
  have h3 : ⟪b, w.fst⟫ = -(c * w.snd * ‖b‖ ^ 2) := by
    have := hw b hb
    rw [real_inner_self_eq_norm_sq] at this
    linarith
  have h4 : (w.snd - c * ⟪b, w.fst⟫) / nu b c = w.snd * nu b c := by
    rw [h3]; field_simp; linear_combination (-w.snd) * hν2
  refine sp_ext ?_ ?_
  · change (Yᗮ.orthogonalProjectionOnto w.fst : E) -
      ((w.snd - c * ⟪b, w.fst⟫) / nu b c * (c / nu b c)) • b = w.fst
    rw [h2, h4]
    have : w.snd * nu b c * (c / nu b c) = c * w.snd := by field_simp
    rw [this, add_sub_cancel_right]
  · change (w.snd - c * ⟪b, w.fst⟫) / nu b c / nu b c = w.snd
    rw [h4]; field_simp

/-- The graph of a function that is linear along `Y` is the preimage of the graph of its restriction
to `Yᗮ`, up to the factor `nu`. -/
lemma mem_graph_iff_projP {Y : Submodule ℝ E} {b : E} {F : E → ℝ} {c : ℝ}
    (hF : ∀ x, ∀ y ∈ Y, F (x + y) = F x + c * ⟪b, y⟫) (hb : b ∈ Y) (p : Sp E) :
    p ∈ graph F ↔ projP Y b c p ∈ graph fun x : Yᗮ => F x / nu b c := by
  have hν := nu_pos b c
  set x : E := (Yᗮ.orthogonalProjectionOnto p.fst : E) with hx
  have hy : p.fst - x ∈ Y := by
    have := Yᗮ.sub_starProjection_mem_orthogonal p.fst
    rwa [Submodule.orthogonal_orthogonal] at this
  have h1 : ⟪b, x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Yᗮ.orthogonalProjectionOnto p.fst).2 b hb
  have h2 := hF x _ hy
  rw [add_sub_cancel, inner_sub_right, h1, sub_zero] at h2
  change p.snd = F p.fst ↔ (p.snd - c * ⟪b, p.fst⟫) / nu b c = F x / nu b c
  rw [div_left_inj' hν.ne', h2, sub_eq_iff_eq_add]

/-- **Lemma 2**, the direction used for the classification. If the graph of `F = a f (r ·)` is
isometric to the graph of `f`, then the same holds, with the factor `a √(1+β²) / √(1+(ar)²β²)`, for
the restriction of `f / √(1+β²)` to `Yᗮ`. -/
theorem reduce {f F : E → ℝ} (hf : Continuous f) (hF : Continuous F) {Y : Submodule ℝ E} {b : E}
    (hb : b ∈ Y) (hadd : ∀ x, ∀ y ∈ Y, f (x + y) = f x + ⟪b, y⟫)
    (hL : ∀ u, (u ∈ recCone f hf ∧ -u ∈ recCone f hf) ↔ u.fst ∈ Y ∧ u.snd = ⟪b, u.fst⟫)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hFf : ∀ x, F x = a * f (r • x))
    (he : GraphIsometric F f) :
    ∃ (B : Sp Yᗮ ≃ₗᵢ[ℝ] Sp Yᗮ) (τ : Sp Yᗮ), ∀ q, q ∈ graph (fun x : Yᗮ => f x / nu b 1) ↔
      B q + τ ∈ graph fun x : Yᗮ => F x / nu b (a * r) := by
  obtain ⟨e⟩ := he
  obtain ⟨A, τ, hA⟩ := exists_extension e.symm
  have hFadd : ∀ x, ∀ y ∈ Y, F (x + y) = F x + (a * r) * ⟪b, y⟫ := fun x y hy => by
    rw [hFf, hFf, smul_add, hadd _ _ (Y.smul_mem r hy), real_inner_smul_right]; ring
  -- the lines of the first graph are mapped to those of the second one
  have hlin : ∀ u, (u.fst ∈ Y ∧ u.snd = ⟪b, u.fst⟫) →
      (A u).fst ∈ Y ∧ (A u).snd = (a * r) * ⟪b, (A u).fst⟫ := by
    intro u hu
    have h1 := (hL u).2 hu
    have h2 : A u ∈ recCone F hF ∧ -A u ∈ recCone F hF := by
      rcases recCone_map hf hF A τ hA with h | h
      · exact ⟨(h u).1 h1.1, by rw [← map_neg]; exact (h _).1 h1.2⟩
      · refine ⟨?_, (h u).1 h1.1⟩
        have := (h _).1 h1.2
        rwa [map_neg, neg_neg] at this
    rw [mem_recCone_scale hf hF ha hr hFf, mem_recCone_scale hf hF ha hr hFf] at h2
    have h3 : (pt (-A u).fst ((a * r)⁻¹ * (-A u).snd) : Sp E) =
        -pt (A u).fst ((a * r)⁻¹ * (A u).snd) := sp_ext rfl (mul_neg _ _)
    rw [h3, hL] at h2
    refine ⟨h2.1, ?_⟩
    have h4 : (a * r)⁻¹ * (A u).snd = ⟪b, (A u).fst⟫ := h2.2
    rw [← h4, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  -- so the lines of the second graph are images of lines of the first one
  let ℓ : ℝ → Submodule ℝ (Sp E) := fun c =>
    { carrier := {u | u.fst ∈ Y ∧ u.snd = c * ⟪b, u.fst⟫}
      add_mem' := fun {u v} hu hv => ⟨Y.add_mem hu.1 hv.1, by
        change u.snd + v.snd = c * ⟪b, u.fst + v.fst⟫
        rw [inner_add_right, hu.2, hv.2]; ring⟩
      zero_mem' := ⟨Y.zero_mem, by change (0 : ℝ) = c * ⟪b, 0⟫; simp⟩
      smul_mem' := fun s u hu => ⟨Y.smul_mem s hu.1, by
        change s * u.snd = c * ⟪b, s • u.fst⟫
        rw [real_inner_smul_right, hu.2]; ring⟩ }
  have hdim : ∀ c, Module.finrank ℝ (ℓ c) = Module.finrank ℝ Y := fun c => by
    refine LinearEquiv.finrank_eq
      { toFun := fun u => ⟨(u : Sp E).fst, u.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨pt y (c * ⟪b, (y : E)⟫), y.2, rfl⟩
        left_inv := fun u => Subtype.ext (sp_ext rfl u.2.2.symm)
        right_inv := fun _ => rfl }
  have hmap : (ℓ 1).map A.toLinearEquiv.toLinearMap = ℓ (a * r) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hlin u ⟨hu.1, by simpa using hu.2⟩
    · rw [LinearEquiv.finrank_map_eq, hdim, hdim]
  have hperp : ∀ q : Sp Yᗮ, embJ Y b (a * r) (projP Y b (a * r) (A (embJ Y b 1 q))) =
      A (embJ Y b 1 q) := by
    intro q
    refine embJ_projP hb _ _ fun y hy => ?_
    have h1 : (pt y ((a * r) * ⟪b, y⟫) : Sp E) ∈ ℓ (a * r) := ⟨hy, rfl⟩
    rw [← hmap] at h1
    obtain ⟨u, hu, huy⟩ := h1
    have huy' : A u = pt y ((a * r) * ⟪b, y⟫) := huy
    have h2 : ⟪A u, A (embJ Y b 1 q)⟫ = 0 := by
      rw [A.inner_map_map, sp_inner, hu.2]
      change ⟪u.fst, (q.fst : E) - (q.snd * (1 / nu b 1)) • b⟫ +
        1 * ⟪b, u.fst⟫ * (q.snd / nu b 1) = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm b u.fst,
        (Submodule.mem_orthogonal _ _).1 q.fst.2 _ hu.1]
      ring
    rw [huy', sp_inner] at h2
    exact h2
  let B₀ : Sp Yᗮ →ₗᵢ[ℝ] Sp Yᗮ :=
    ⟨projP Y b (a * r) ∘ₗ A.toLinearEquiv.toLinearMap ∘ₗ embJ Y b 1, fun q => by
      change ‖projP Y b (a * r) (A (embJ Y b 1 q))‖ = ‖q‖
      rw [← norm_embJ hb (a * r), hperp, A.norm_map, norm_embJ hb]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective B₀
    (LinearMap.injective_iff_surjective.1 B₀.injective), projP Y b (a * r) τ, fun q => ?_⟩
  have h1 := mem_graph_iff_projP (c := 1) (F := f) (fun x y hy => by rw [hadd x y hy, one_mul]) hb
    (embJ Y b 1 q)
  rw [projP_embJ hb] at h1
  rw [← h1, hA, mem_graph_iff_projP hFadd hb, map_add]
  rfl

end RigidFunctions
