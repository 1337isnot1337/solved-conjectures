import Conjectures.AugmentedChowSimplexMinimum.Fan

/-!
# The local `h`-polynomials at a vertex of a polytope (Lemma 3)
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset Module

set_option linter.unusedSectionVars false

section embed

variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α] [PartialOrder β] [LocallyFiniteOrder β]

/-- The toric `g`-polynomial only depends on the interval. -/
lemma toricG_embed (f : α ↪o β) {r : α → ℕ} {s : β → ℕ} {k : ℕ} (hk : ∀ a, s (f a) = r a + k)
    (hf : ∀ x z b, f x ≤ b → b ≤ f z → b ∈ Set.range f) (hs : IsEulerian s) {x z : α} (h : x ≤ z) :
    toricG s (f x) (f z) = toricG r x z := by
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [(toricG_eq_gam hs _ _ (f.lt_iff_lt.2 h)).1, (toricG_eq_gam (IsEulerian.of_embed f hk hf hs) _ _ h).1,
    cdx_embed f hk (fun x z b h1 h2 => hf x z b h1.le h2.le)]

end embed

section vertex

variable {N : ℕ} {P : Polytope N} {V : Face P} {v : Eu N} (hv : v ∈ P.carrier) (hV : V.1 = {v})
include hv hV

lemma coneOf_le_iff {F G : Face P} (hG : v ∈ G.1) : coneOf v F ⊆ coneOf v G ↔ F ≤ G := by
  refine ⟨fun h x hx => ?_, coneOf_mono⟩
  obtain ⟨ψ, h1, h2⟩ := face_fun P G
  have h3 : ψ (x - v, 0) = 0 := by
    rcases mem_coneOf.1 (h (sub_mem_coneOf hx)) with h4 | ⟨t, _, y, hy, h4⟩
    · rw [h4]; exact map_zero ψ
    · rw [h4, show ((t • (y - v), 0) : Eu N × ℝ) = t • (y - v, 0) by simp, map_smul, map_lift_sub,
        ((h2 y).1 hy).2, ((h2 v).1 hG).2]; simp
  rw [map_lift_sub, ((h2 v).1 hG).2, sub_zero] at h3
  exact (h2 x).2 ⟨F.2.subset hx, h3⟩

lemma coneOf_le_iff' {F G : Face P} (hF : v ∉ F.1) (hG : v ∉ G.1) : coneOf v F ⊆ coneOf v G ↔ F ≤ G := by
  refine ⟨fun h x hx => ?_, coneOf_mono⟩
  have h1 := vgauge_eq hv hF hx zero_le_one
  rw [one_smul] at h1
  have hxv : x - v ≠ 0 := fun h => hF (sub_eq_zero.1 h ▸ hx)
  rcases mem_coneOf.1 (h (sub_mem_coneOf hx)) with h4 | ⟨t, ht, y, hy, h4⟩
  · exact absurd h4 hxv
  · rw [h4, vgauge_eq hv hG hy ht.le] at h1
    rw [h1, one_smul] at h4
    rwa [sub_left_inj.1 h4]

/-- The faces containing `v` are the cones of the fan of faces of the cone at `v`. -/
noncomputable def vertexIso : {F : Face P // V ≤ F} ≃o (vertexFan hv hV).Cone :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun F => ⟨coneOf v F.1, F.1, (V_le_iff hv hV _).1 F.2, rfl⟩)
    fun _ G => coneOf_le_iff hv hV ((V_le_iff hv hV _).1 G.2)) (by
      rintro ⟨_, F, hF, rfl⟩; exact ⟨⟨F, (V_le_iff hv hV _).2 hF⟩, rfl⟩)

/-- The faces not containing `v` are the cones of the subdivided fan. -/
noncomputable def awayIso : {F : Face P // ¬ V ≤ F} ≃o (awayFan hv hV).Cone :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun F => ⟨coneOf v F.1, F.1, fun h => F.2 ((V_le_iff hv hV _).2 h), rfl⟩)
    fun F G => coneOf_le_iff' hv hV (fun h => F.2 ((V_le_iff hv hV _).2 h)) fun h => G.2 ((V_le_iff hv hV _).2 h)) (by
      rintro ⟨_, F, hF, rfl⟩; exact ⟨⟨F, fun h => hF ((V_le_iff hv hV _).1 h)⟩, rfl⟩)

lemma coneDim_vertex (F : {F : Face P // V ≤ F}) :
    frank P F.1 = coneDim _ (vertexIso hv hV F) + 1 := by
  rw [← frank_of_mem P F.1 ((V_le_iff hv hV _).1 F.2), ← span_coneOf]; rfl

lemma coneDim_away (F : {F : Face P // ¬ V ≤ F}) : frank P F.1 = coneDim _ (awayIso hv hV F) := by
  rw [← frank_of_notMem P F.1 hv (fun h => F.2 ((V_le_iff hv hV _).2 h)), ← span_coneOf]; rfl

noncomputable instance (p : Face P → Prop) : LocallyFiniteOrder {F : Face P // p F} := by
  classical exact Fintype.toLocallyFiniteOrder

lemma toricG_vertex {x y : Face P} (hx : V ≤ x) (hxy : x ≤ y) :
    toricG (coneDim (vertexFan hv hV)) (vertexIso hv hV ⟨x, hx⟩) (vertexIso hv hV ⟨y, hx.trans hxy⟩) =
      toricG (frank P) x y := by
  have hE := isEulerian_face P
  have hf : ∀ (a b : {F : Face P // V ≤ F}) (c : Face P), a.1 ≤ c → c ≤ b.1 →
      c ∈ Set.range (OrderEmbedding.subtype fun F => V ≤ F) := fun a b c h1 _ => ⟨⟨c, a.2.trans h1⟩, rfl⟩
  have h1 : IsEulerian fun F : {F : Face P // V ≤ F} => coneDim _ (vertexIso hv hV F) :=
    IsEulerian.of_embed (OrderEmbedding.subtype _) (coneDim_vertex hv hV) hf hE
  have h2 : IsEulerian (coneDim (vertexFan hv hV)) :=
    IsEulerian.of_embed (vertexIso hv hV).symm.toOrderEmbedding (k := 0) (fun σ => by
      change coneDim _ (vertexIso hv hV ((vertexIso hv hV).symm σ)) = _
      rw [OrderIso.apply_symm_apply, add_zero]) (fun _ _ b _ _ => (vertexIso hv hV).symm.surjective b) h1
  refine (toricG_embed (vertexIso hv hV).toOrderEmbedding (r := fun F => coneDim _ (vertexIso hv hV F)) (k := 0)
    (fun _ => rfl) (fun _ _ b _ _ => (vertexIso hv hV).surjective b) h2 (show (⟨x, hx⟩ : {F : Face P // V ≤ F}) ≤ ⟨y, _⟩ from hxy)).trans ?_
  exact (toricG_embed (OrderEmbedding.subtype _) (coneDim_vertex hv hV) hf hE
    (show (⟨x, hx⟩ : {F : Face P // V ≤ F}) ≤ ⟨y, _⟩ from hxy)).symm

lemma toricG_away {F : Face P} (hF : ¬ V ≤ F) :
    toricG (coneDim (awayFan hv hV)) (awayFan hv hV).zero (awayIso hv hV ⟨F, hF⟩) = toricG (frank P) ⊥ F := by
  have hE := isEulerian_face P
  have h0 : ¬ V ≤ ⊥ := fun h => (V_le_iff hv hV ⊥).1 h
  have hf : ∀ (a b : {F : Face P // ¬ V ≤ F}) (c : Face P), a.1 ≤ c → c ≤ b.1 →
      c ∈ Set.range (OrderEmbedding.subtype fun F => ¬ V ≤ F) := fun a b c _ h2 => ⟨⟨c, fun h => b.2 (h.trans h2)⟩, rfl⟩
  have h1 : IsEulerian fun F : {F : Face P // ¬ V ≤ F} => coneDim _ (awayIso hv hV F) :=
    IsEulerian.of_embed (OrderEmbedding.subtype _) (k := 0) (coneDim_away hv hV) hf hE
  have h2 : IsEulerian (coneDim (awayFan hv hV)) :=
    IsEulerian.of_embed (awayIso hv hV).symm.toOrderEmbedding (k := 0) (fun σ => by
      change coneDim _ (awayIso hv hV ((awayIso hv hV).symm σ)) = _
      rw [OrderIso.apply_symm_apply, add_zero]) (fun _ _ b _ _ => (awayIso hv hV).symm.surjective b) h1
  have h3 : (awayFan hv hV).zero = awayIso hv hV ⟨⊥, h0⟩ := by
    refine Subtype.ext ?_
    change ({0} : Set (Eu N)) = coneOf v (⊥ : Face P)
    ext z
    rw [mem_coneOf]
    constructor
    · intro h; exact Or.inl h
    · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
      · rfl
      · exact hx.elim
  rw [h3]
  refine (toricG_embed (awayIso hv hV).toOrderEmbedding (r := fun F => coneDim _ (awayIso hv hV F)) (k := 0)
    (fun _ => rfl) (fun _ _ b _ _ => (awayIso hv hV).surjective b) h2 (show (⟨⊥, h0⟩ : {F : Face P // ¬ V ≤ F}) ≤ ⟨F, hF⟩ from (bot_le : ⊥ ≤ F))).trans ?_
  exact (toricG_embed (OrderEmbedding.subtype _) (k := 0) (coneDim_away hv hV) hf hE
    (show (⟨⊥, h0⟩ : {F : Face P // ¬ V ≤ F}) ≤ ⟨F, hF⟩ from (bot_le : ⊥ ≤ F))).symm

end vertex

/-- **Lemma 3.** The local `h`-polynomials at a vertex `V` of a polytope are symmetric, have
nonnegative coefficients and are unimodal. -/
theorem locH_vertex (hK : KaruRHL) {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) (x : Face P) (hx : V ≤ x) :
    (locH (frank P) V x).natDegree ≤ frank P x - 1 ∧
      reflect (frank P x - 1) (locH (frank P) V x) = locH (frank P) V x ∧
      (∀ i, 0 ≤ (locH (frank P) V x).coeff i) ∧
      ∀ i, 2 * (i + 1) ≤ frank P x - 1 → (locH (frank P) V x).coeff i ≤ (locH (frank P) V x).coeff (i + 1) := by
  classical
  obtain ⟨v, hv, hVv⟩ := exists_vertex P hV
  obtain ⟨lam, h1, h2⟩ := hK N _ _ (isSubdivision_away hv hVv) ⟨_, relStrictlyConvex_vgauge hv hVv⟩
  have hE := isEulerian_face P
  let L : Face P → ℝ[X] := fun x => if hx : V ≤ x then lam (vertexIso hv hVv ⟨x, hx⟩) else 0
  have hL : ∀ x (hx : V ≤ x), L x = lam (vertexIso hv hVv ⟨x, hx⟩) := fun x hx => dite_eq_left hx
  have key : ∀ x : Face P, V ≤ x → L x = locH (frank P) V x := by
    intro y
    refine WellFoundedLT.induction (motive := fun x => V ≤ x → L x = locH (frank P) V x) y ?_
    intro y ih hy
    have h3 := h2 (vertexIso hv hVv ⟨y, hy⟩)
    have h4 : ∑ τ : (awayFan hv hVv).Cone with τ.1 ⊆ (vertexIso hv hVv ⟨y, hy⟩).1,
        toricG (coneDim (awayFan hv hVv)) (awayFan hv hVv).zero τ *
          (X - 1) ^ (coneDim (vertexFan hv hVv) (vertexIso hv hVv ⟨y, hy⟩) - coneDim (awayFan hv hVv) τ) =
        ∑ F ∈ Ico ⊥ y with ¬ V ≤ F, toricG (frank P) ⊥ F * (X - 1) ^ (frank P y - frank P F - 1) := by
      symm
      refine sum_bij (fun F hF => awayIso hv hVv ⟨F, (mem_filter.1 hF).2⟩) ?_ ?_ ?_ ?_
      · intro F hF
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        exact (coneOf_le_iff hv hVv ((V_le_iff hv hVv _).1 hy)).2 (mem_Ico.1 (mem_filter.1 hF).1).2.le
      · intro F _ G _ h
        exact congrArg Subtype.val ((awayIso hv hVv).injective h)
      · intro τ hτ
        obtain ⟨⟨F, hF⟩, rfl⟩ := (awayIso hv hVv).surjective τ
        have h5 : F ≤ y := (coneOf_le_iff hv hVv ((V_le_iff hv hVv _).1 hy)).1 (mem_filter.1 hτ).2
        exact ⟨F, mem_filter.2 ⟨mem_Ico.2 ⟨bot_le, lt_of_le_of_ne h5 (by rintro rfl; exact hF hy)⟩, hF⟩, rfl⟩
      · intro F hF
        rw [toricG_away]
        have e1 := coneDim_vertex hv hVv ⟨y, hy⟩
        have e2 := coneDim_away hv hVv ⟨F, (mem_filter.1 hF).2⟩
        change frank P y = _ at e1
        change frank P F = _ at e2
        congr 2
        omega
    have h5 : ∑ τ : (vertexFan hv hVv).Cone with τ ≤ vertexIso hv hVv ⟨y, hy⟩, lam τ *
        reflect (coneDim (vertexFan hv hVv) (vertexIso hv hVv ⟨y, hy⟩) - coneDim (vertexFan hv hVv) τ)
          (toricG (coneDim (vertexFan hv hVv)) τ (vertexIso hv hVv ⟨y, hy⟩)) =
        ∑ x ∈ Icc V y, L x * ghat (frank P) x y := by
      symm
      refine sum_bij (fun x hx => vertexIso hv hVv ⟨x, (mem_Icc.1 hx).1⟩) ?_ ?_ ?_ ?_
      · intro F hF
        exact mem_filter.2 ⟨mem_univ _, (vertexIso hv hVv).le_iff_le.2 (mem_Icc.1 hF).2⟩
      · intro F _ G _ h
        exact congrArg Subtype.val ((vertexIso hv hVv).injective h)
      · intro τ hτ
        obtain ⟨⟨F, hF⟩, rfl⟩ := (vertexIso hv hVv).surjective τ
        exact ⟨F, mem_Icc.2 ⟨hF, (vertexIso hv hVv).le_iff_le.1 (mem_filter.1 hτ).2⟩, rfl⟩
      · intro F hF
        obtain ⟨hF1, hF2⟩ := mem_Icc.1 hF
        have e1 := coneDim_vertex hv hVv ⟨y, hy⟩
        have e2 := coneDim_vertex hv hVv ⟨F, hF1⟩
        change frank P y = _ at e1
        change frank P F = _ at e2
        rw [toricG_vertex hv hVv hF1 hF2, hL F hF1]
        congr 1
        rcases hF2.eq_or_lt with rfl | h6
        · simp
        · have := hE.mono h6
          rw [ghat_lt _ h6, hat]
          congr 1
          omega
    rw [h4, h5, three_one (frank P) hy, ← Ico_insert_right hy, sum_insert (by simp), sum_insert (by simp),
      sum_congr rfl fun x hx => by rw [← ih x (mem_Ico.1 hx).2 (mem_Ico.1 hx).1]] at h3
    simpa using h3.symm
  have e := coneDim_vertex hv hVv ⟨x, hx⟩
  change frank P x = _ at e
  obtain ⟨h3, h4, h5, h6⟩ := h1 (vertexIso hv hVv ⟨x, hx⟩)
  rw [← key x hx, hL x hx, show frank P x - 1 = coneDim (vertexFan hv hVv) (vertexIso hv hVv ⟨x, hx⟩) by omega]
  exact ⟨h4, h5, h3, h6⟩

/-- The truncated difference of the local `h`-polynomial has nonnegative coefficients. -/
lemma nab_vertex (hK : KaruRHL) {N : ℕ} (P : Polytope N) {V : Face P} (hV : frank P V = 1) (x : Face P) (hx : V ≤ x) :
    (locH (frank P) V x).natDegree ≤ frank P x - 1 ∧
      reflect (frank P x - 1) (locH (frank P) V x) = locH (frank P) V x ∧ PNN (nab (frank P) V x) := by
  obtain ⟨h1, h2, h3, h4⟩ := locH_vertex hK P hV x hx
  refine ⟨h1, h2, fun i => ?_⟩
  rw [nab, coeff_tr]
  split_ifs with h
  · cases i with
    | zero => rw [coeff_one_sub_X_mul_zero]; exact h3 0
    | succ i => rw [coeff_one_sub_X_mul_succ]; exact sub_nonneg.2 (h4 i h)
  · exact le_rfl

end AugmentedChowSimplexMinimum
