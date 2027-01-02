import Conjectures.AugmentedChowSimplexMinimum.Shelling
import Conjectures.AugmentedChowSimplexMinimum.Chow

/-!
# Polar polytopes

Every polytope `P` has a polar polytope: a polytope whose face lattice is dual to the face lattice of
`P`. It is the convex hull of the normals of the facets of `P`, with respect to a point in the relative
interior of `P`.
-/

namespace AugmentedChowSimplexMinimum

open Finset Module

variable {N : ℕ}

/-- A face has a point that is in no smaller face. -/
lemma exists_relint_face (P : Polytope N) {G : Face P} (hG : G ≠ ⊥) : ∃ g ∈ G.1, ∀ F : Face P, g ∈ F.1 → G ≤ F := by
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨I, _, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := G.1) (by rw [← hs]; exact G.2)
  let p : s → Eu N := fun i => i.1
  have hne : I.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    exact hG (Subtype.ext (by rw [h3]; simp; rfl))
  have hp : ∀ i, p i ∈ P.carrier := fun i => by rw [hs]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hc : (0 : ℝ) < #I := Nat.cast_pos.2 hne.card_pos
  let w : s → ℝ := fun _ => (#I : ℝ)⁻¹
  have hw : ∑ i ∈ I, w i = 1 := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  refine ⟨∑ i ∈ I, w i • p i, ?_, fun F hF => ?_⟩
  · exact (face_convex P G).sum_mem (fun _ _ => by positivity) hw fun i hi => by
      rw [h3]; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  obtain ⟨ψ, h1, h2⟩ := face_fun P F
  have h4 := ((h2 _).1 hF).2
  rw [← hw, ← sum_lift, map_sum, sum_eq_zero_iff_of_nonpos fun i _ => by
    rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h1 _ (hp i))] at h4
  refine h3.le.trans (convexHull_min ?_ (face_convex P F))
  rintro _ ⟨i, hi, rfl⟩
  have h5 := h4 i hi
  rw [map_smul, smul_eq_mul] at h5
  exact (h2 _).2 ⟨hp i, (mul_eq_zero.1 h5).resolve_left (by positivity)⟩

/-- From an interior point one can go a small step in every direction. -/
lemma exists_step (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤) {y : Eu N}
    (hy : y ∈ vectorSpan ℝ P.carrier) : ∃ ε > (0 : ℝ), q + ε • y ∈ P.carrier := by
  have hconv : Convex ℝ P.carrier := face_convex P ⊤
  rw [vectorSpan_eq_span_vsub_set_right ℝ hq] at hy
  let C : Eu N → Prop := fun y => ∃ ε > (0 : ℝ), q + ε • y ∈ P.carrier
  have hadd : ∀ a b, C a → C b → C (a + b) := by
    rintro a b ⟨ε, h1, h2⟩ ⟨δ, h3, h4⟩
    have h5 : 0 < ε + δ := add_pos h1 h3
    refine ⟨ε * δ / (ε + δ), by positivity, ?_⟩
    have h6 := hconv h2 h4 (show 0 ≤ δ / (ε + δ) by positivity) (show 0 ≤ ε / (ε + δ) by positivity) (by field_simp; ring)
    convert h6 using 1
    have h7 : q = (δ / (ε + δ)) • q + (ε / (ε + δ)) • q := by
      rw [← add_smul, show δ / (ε + δ) + ε / (ε + δ) = 1 by field_simp; ring, one_smul]
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, show δ / (ε + δ) * ε = ε * δ / (ε + δ) by ring,
      show ε / (ε + δ) * δ = ε * δ / (ε + δ) by ring]
    nth_rewrite 1 [h7]
    abel
  have hsmul : ∀ (t : ℝ) a, 0 < t → C a → C (t • a) := by
    rintro t a ht ⟨ε, h1, h2⟩
    exact ⟨ε / t, by positivity, by rwa [smul_smul, div_mul_cancel₀ _ ht.ne']⟩
  have h0 : C 0 := ⟨1, one_pos, by simpa using hq⟩
  have key : C y ∧ C (-y) := by
    refine Submodule.span_induction (p := fun y _ => C y ∧ C (-y)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨1, one_pos, by simpa using hx⟩, ?_⟩
      obtain ⟨G, h1, _, h3⟩ := exists_smallest P hq
      rw [hq' G h1] at h3
      obtain ⟨ε, h4, h5⟩ := h3 x hx
      refine ⟨ε, h4, ?_⟩
      rw [show -(x -ᵥ q) = q - x by simp]; exact h5
    · exact ⟨h0, by rw [neg_zero]; exact h0⟩
    · rintro a b _ _ ⟨h1, h2⟩ ⟨h3, h4⟩
      exact ⟨hadd a b h1 h3, by rw [neg_add]; exact hadd _ _ h2 h4⟩
    · rintro t a _ ⟨h1, h2⟩
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h3 := hsmul (-t) _ (neg_pos.2 ht) h1
        have h4 := hsmul (-t) _ (neg_pos.2 ht) h2
        exact ⟨by rwa [neg_smul_neg] at h4, by rwa [neg_smul] at h3⟩
      · rw [zero_smul, neg_zero]; exact ⟨h0, h0⟩
      · exact ⟨hsmul t _ ht h1, by rw [← smul_neg]; exact hsmul t _ ht h2⟩
  exact key.1

section normals

variable (P : Polytope N) {q : Eu N} (hq : q ∈ P.carrier) (hq' : ∀ F : Face P, q ∈ F.1 → F = ⊤)
  {a : {F : Face P // F ⋖ ⊤} → Eu N →ₗ[ℝ] ℝ}
  (ha : ∀ F, ∀ x ∈ P.carrier, a F (x - q) ≤ 1 ∧ (a F (x - q) = 1 ↔ x ∈ F.1.1))
include hq hq' ha

/-- In every direction there is a facet with a positive normal, and the polytope is described by the
inequalities of its facets. -/
lemma exists_facet_dir {y : Eu N} (hy : y ∈ vectorSpan ℝ P.carrier) (hy0 : y ≠ 0) :
    ∃ F, 0 < a F y ∧ (a F y ≤ 1 → q + y ∈ P.carrier) := by
  obtain ⟨ε, h1, h2⟩ := exists_step P hq hq' hy
  obtain ⟨G, z, s, h3, h4, h5, h6, _⟩ := exists_exit P (v := q) h2 (by simp [h1.ne', hy0])
  have hG : G < ⊤ := lt_of_le_of_ne le_top (by rintro rfl; exact h3 hq)
  obtain ⟨F, h7, h8⟩ := exists_coatom_le hG
  have h9 := ((ha ⟨F, h7⟩ z (G.2.subset h4)).2).2 (h8 h4)
  have h10 : z - q = (s * ε) • y := by rw [h6, add_sub_cancel_left, smul_smul]
  have h11 : 0 < s * ε := by positivity
  rw [h10, map_smul, smul_eq_mul] at h9
  refine ⟨⟨F, h7⟩, pos_of_mul_pos_right (h9 ▸ one_pos) h11.le, fun h12 => ?_⟩
  have h13 : 1 ≤ s * ε := by rw [← h9]; exact mul_le_of_le_one_right h11.le h12
  have h14 := (face_convex P ⊤) (show q ∈ (⊤ : Face P).1 from hq) (show z ∈ (⊤ : Face P).1 from G.2.subset h4)
    (show 0 ≤ 1 - (s * ε)⁻¹ by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h13) (inv_nonneg.2 h11.le) (by ring)
  have h15 : q + y = (1 - (s * ε)⁻¹) • q + (s * ε)⁻¹ • z := by
    rw [← sub_add_cancel z q, h10, smul_add, smul_smul, inv_mul_cancel₀ h11.ne']; module
  rw [h15]; exact h14

/-- A face is determined by the facets containing it. -/
lemma le_of_facets {G G' : Face P} (h : ∀ F : Face P, F ⋖ ⊤ → G' ≤ F → G ≤ F) : G ≤ G' := by
  intro x hx
  have hxP := G.2.subset hx
  have hsub : ∀ x ∈ P.carrier, x - q ∈ vectorSpan ℝ P.carrier := fun x hx => vsub_mem_vectorSpan ℝ hx hq
  by_cases hG' : G' = ⊥
  · subst hG'
    exfalso
    have h1 : ∀ F, a F (x - q) = 1 := fun F => ((ha F x hxP).2).2 (h F.1 F.2 bot_le hx)
    by_cases h2 : q - x = 0
    · obtain ⟨F, h3, _⟩ := exists_coatom_le (face_bot_lt_top P)
      have h4 := h1 ⟨F, h3⟩
      rw [← neg_sub, h2, neg_zero, map_zero] at h4
      exact zero_ne_one h4
    · obtain ⟨F, h3, _⟩ := exists_facet_dir P hq hq' ha (y := q - x)
        (by rw [← neg_sub]; exact Submodule.neg_mem _ (hsub x hxP)) h2
      rw [← neg_sub, map_neg, h1] at h3
      linarith
  · obtain ⟨g, h1, h2⟩ := exists_relint_face P hG'
    have hgP := G'.2.subset h1
    obtain ⟨ψ, h3, h4⟩ := face_fun P G'
    have h5 : ∃ ε > (0 : ℝ), ∀ F, a F (g - q) + ε * a F (g - x) ≤ 1 := by
      have h6 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ F, a F (g - q) + ε * a F (g - x) ≤ 1 := by
        refine Filter.eventually_all.2 fun F => ?_
        by_cases h7 : g ∈ F.1.1
        · have h8 : a F (g - x) = 0 := by
            rw [← sub_sub_sub_cancel_right g x q, map_sub, ((ha F g hgP).2).2 h7,
              ((ha F x hxP).2).2 (h F.1 F.2 (h2 _ h7) hx), sub_self]
          exact Filter.Eventually.of_forall fun ε => by rw [h8, mul_zero, add_zero]; exact (ha F g hgP).1
        · have h8 : 0 < 1 - a F (g - q) := sub_pos.2 (lt_of_le_of_ne (ha F g hgP).1 fun h9 => h7 (((ha F g hgP).2).1 h9))
          exact (eventually_pos (β := -a F (g - x)) h8).mono fun ε h9 => by linarith
      obtain ⟨ε, h7, h8⟩ := (h6.and self_mem_nhdsWithin).exists
      exact ⟨ε, h8, h7⟩
    obtain ⟨ε, h6, h7⟩ := h5
    have h8 : g + ε • (g - x) ∈ P.carrier := by
      by_cases h9 : (g - q) + ε • (g - x) = 0
      · have : g + ε • (g - x) = q := by
          rw [← sub_eq_zero, ← h9]; abel
        rw [this]; exact hq
      · have h10 : (g - q) + ε • (g - x) ∈ vectorSpan ℝ P.carrier :=
          Submodule.add_mem _ (hsub g hgP) (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hgP hxP))
        obtain ⟨F, _, h11⟩ := exists_facet_dir P hq hq' ha h10 h9
        have h12 := h11 (by rw [map_add, map_smul, smul_eq_mul]; exact h7 F)
        convert h12 using 1; abel
    have h9 := h3 _ h8
    have h10 : ((g + ε • (g - x), 1) : Eu N × ℝ) = (g, 1) + ε • (g - x, 0) := by simp
    rw [h10, map_add, map_smul, map_lift_sub, ((h4 g).1 h1).2, smul_eq_mul] at h9
    have h11 := h3 x hxP
    refine (h4 x).2 ⟨hxP, le_antisymm h11 ?_⟩
    have h12 : ε * ψ (x, 1) ≥ 0 := by linarith
    exact nonneg_of_mul_nonneg_right h12 h6

end normals

/-- **Polar polytopes.** Every polytope has a polytope with the dual face lattice. -/
theorem exists_polar (P : Polytope N) : ∃ (M : ℕ) (Q : Polytope M) (f : Face P → Face Q),
    (∀ F G, f F ≤ f G ↔ G ≤ F) ∧ Function.Surjective f := by
  classical
  obtain ⟨q, hq, hq'⟩ := exists_interior P
  have hT : ∀ F : {F : Face P // F ⋖ ⊤}, ∃ a : Eu N →ₗ[ℝ] ℝ, ∀ x ∈ P.carrier, a (x - q) ≤ 1 ∧ (a (x - q) = 1 ↔ x ∈ F.1.1) :=
    fun F => exists_normal hq fun h => F.2.ne (hq' _ h)
  choose a ha using hT
  let E := vectorSpan ℝ P.carrier
  let w : {F : Face P // F ⋖ ⊤} → Dual ℝ E × ℝ := fun F => ((a F).domRestrict E, 1)
  have hw : Pos w := ⟨LinearMap.snd ℝ _ _, fun _ => one_pos⟩
  have : Nonempty {F : Face P // F ⋖ ⊤} := by
    obtain ⟨F, h3, _⟩ := exists_coatom_le (face_bot_lt_top P)
    exact ⟨⟨F, h3⟩⟩
  obtain ⟨M, Q, ⟨e⟩⟩ := exists_realize hw
  have hI : ∀ G : Face P, IsF w (univ.filter fun F => G ≤ F.1) := by
    intro G
    by_cases hG : G = ⊥
    · subst hG
      exact ⟨0, fun _ => le_rfl, fun F => by simp⟩
    · obtain ⟨g, h1, h2⟩ := exists_relint_face P hG
      have hgP := G.2.subset h1
      let y : E := ⟨g - q, vsub_mem_vectorSpan ℝ hgP hq⟩
      refine ⟨(Dual.eval ℝ E y).comp (LinearMap.fst ℝ _ _) - LinearMap.snd ℝ _ _, fun F => ?_, fun F => ?_⟩
      · change a F (g - q) - 1 ≤ 0
        exact sub_nonpos.2 (ha F g hgP).1
      · rw [mem_filter]
        change _ ↔ a F (g - q) - 1 = 0
        rw [sub_eq_zero, (ha F g hgP).2]
        exact ⟨fun h => h.2 h1, fun h => ⟨mem_univ _, h2 _ h⟩⟩
  refine ⟨M, Q, fun G => e ⟨_, hI G⟩, fun G G' => ?_, fun H => ?_⟩
  · rw [e.le_iff_le]
    constructor
    · intro h
      exact le_of_facets P hq hq' ha fun F hF hF' =>
        (mem_filter.1 (h (mem_filter.2 ⟨mem_univ (⟨F, hF⟩ : {F : Face P // F ⋖ ⊤}), hF'⟩))).2
    · intro h F hF
      exact mem_filter.2 ⟨mem_univ _, h.trans (mem_filter.1 hF).2⟩
  · obtain ⟨⟨I, φ, h1, h2⟩, rfl⟩ := e.surjective H
    suffices h : ∃ G : Face P, ∀ F : {F : Face P // F ⋖ ⊤}, F ∈ I ↔ G ≤ F.1 by
      obtain ⟨G, hG⟩ := h
      exact ⟨G, congrArg e (Subtype.ext (by ext F; rw [hG F]; simp))⟩
    let y : E := (evalEquiv ℝ E).symm (φ.comp (LinearMap.inl ℝ _ _))
    let t : ℝ := φ (0, 1)
    have h3 : ∀ F, φ (w F) = a F y.1 + t := by
      intro F
      have h4 : w F = ((a F).domRestrict E, 0) + (0, 1) := by simp [w]
      have h5 : (a F).domRestrict E y = φ ((a F).domRestrict E, 0) := by
        have h6 : evalEquiv ℝ E y = φ.comp (LinearMap.inl ℝ _ _) := (evalEquiv ℝ E).apply_symm_apply _
        have h7 := congrArg (fun L => L ((a F).domRestrict E)) h6
        exact h7
      rw [h4, map_add, ← h5]; rfl
    simp only [h3] at h1 h2
    rcases lt_or_ge t 0 with ht | ht
    · have h4 : q + (-t)⁻¹ • y.1 ∈ P.carrier := by
        by_cases h5 : (-t)⁻¹ • y.1 = 0
        · rw [h5, add_zero]; exact hq
        · obtain ⟨F, _, h6⟩ := exists_facet_dir P hq hq' ha (Submodule.smul_mem E _ y.2) h5
          refine h6 ?_
          rw [map_smul, smul_eq_mul, inv_mul_le_one₀ (neg_pos.2 ht)]
          linarith [h1 F]
      obtain ⟨G, h5, h6, _⟩ := exists_smallest P h4
      refine ⟨G, fun F => ?_⟩
      have h7 : G ≤ F.1 ↔ q + (-t)⁻¹ • y.1 ∈ F.1.1 := ⟨fun h => h h5, h6 _⟩
      rw [h7, ← (ha F _ h4).2, add_sub_cancel_left, map_smul, smul_eq_mul, inv_mul_eq_one₀ (neg_pos.2 ht).ne', h2]
      constructor <;> intro h <;> linarith
    · have h4 : y.1 = 0 := by
        by_contra h5
        obtain ⟨F, h6, _⟩ := exists_facet_dir P hq hq' ha y.2 h5
        linarith [h1 F]
      have h5 : t = 0 := by
        obtain ⟨F⟩ := this
        have := h1 F
        rw [h4, map_zero, zero_add] at this
        exact le_antisymm this ht
      exact ⟨⊥, fun F => iff_of_true ((h2 F).2 (by rw [h4, h5, map_zero, add_zero])) bot_le⟩

/-- The ranks in the face lattices of a polytope and a polar polytope. -/
lemma frank_polar {P : Polytope N} {M : ℕ} {Q : Polytope M} (f : Face P → Face Q) (hle : ∀ F G, f F ≤ f G ↔ G ≤ F)
    (hf : Function.Surjective f) (F : Face P) : frank Q (f F) + frank P F = P.dim + 1 := by
  have hE := isEulerian_face P
  let g := Function.surjInv hf
  have hg : ∀ G, f (g G) = G := Function.surjInv_eq hf
  have hinj : Function.Injective f := fun a b h => le_antisymm ((hle b a).1 h.ge) ((hle a b).1 h.le)
  have hg' : ∀ F, g (f F) = F := fun F => hinj (hg _)
  have h1 : ∀ F, frank P F ≤ P.dim + 1 := fun F => frank_top P ▸ hE.mono.monotone le_top
  let ρ : Face Q → ℕ := fun G => P.dim + 1 - frank P (g G)
  have hk : ∀ F, ρ (f F) + frank P F = P.dim + 1 := fun F => by
    have := h1 F
    change P.dim + 1 - frank P (g (f F)) + _ = _
    rw [hg']; omega
  have h2 := IsEulerian.dual f hle hk hf hE
  have h3 : g ⊥ = ⊤ := by
    have h4 : f ⊤ ≤ f (g ⊥) := (hle _ _).2 le_top
    rw [hg, le_bot_iff] at h4
    rw [← h4, hg']
  have h4 := rank_unique h2 (isEulerian_face Q) (by
    change P.dim + 1 - frank P (g ⊥) = _
    rw [h3, frank_top, frank_bot, Nat.sub_self]) (f F)
  rw [← h4]; exact hk F

section polar

variable {M : ℕ} {P : Polytope N} {P' : Polytope M} (f : Face P → Face P') (hle : ∀ F G, f F ≤ f G ↔ G ≤ F)
  (hf : Function.Surjective f)
include hle hf

lemma polar_bot : f ⊥ = ⊤ := by
  obtain ⟨G, hG⟩ := hf ⊤
  exact top_le_iff.1 (hG ▸ (hle G ⊥).2 bot_le)

lemma polar_top : f ⊤ = ⊥ := by
  obtain ⟨G, hG⟩ := hf ⊥
  exact le_bot_iff.1 (hG ▸ (hle ⊤ G).2 le_top)

/-- The `cd`-index of a polar polytope is the reversed `cd`-index. -/
theorem cdIndex_polar : cdIndex P' = revCD (cdIndex P) ∧ P'.dim = P.dim := by
  have hk := frank_polar f hle hf
  constructor
  · rw [cdIndex, cdIndex, ← cdx_dual f hle (isEulerian_face P) hk hf ⊥ ⊤ (face_bot_lt_top P), polar_bot f hle hf,
      polar_top f hle hf]
  · have := hk ⊥
    rw [polar_bot f hle hf, frank_bot, frank_top] at this; omega

end polar

end AugmentedChowSimplexMinimum
