import Conjectures.ErdosPurdyTriangleShapes.Match
import Conjectures.ErdosPurdyIsoscelesTriangles.Embed

/-!
# A maximizing set split into regular parts

Every point of a maximizing set lies in almost the average number of triangles.  Replacing it by a
new point with the same distances as a part of large degree proves this before any structure is
known.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Count

variable {S : Finset E} {Q : Finset (Finset E)}

lemma card_union_parts (hd : (Q : Set (Finset E)).PairwiseDisjoint id) :
    (#(Q.biUnion id) : ℝ) = ∑ X ∈ Q, (#X : ℝ) := by
  rw [card_biUnion hd]; push_cast; rfl

lemma card_rest (hQ : ∀ X ∈ Q, X ⊆ S) (hd : (Q : Set (Finset E)).PairwiseDisjoint id) {κ : ℝ}
    (hS : (#S : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + κ * #S) : (#(S \ Q.biUnion id) : ℝ) ≤ κ * #S := by
  have h1 : #(S \ Q.biUnion id) + #(Q.biUnion id) = #S :=
    card_sdiff_add_card_eq_card (biUnion_subset.2 hQ)
  have h2 : (#(S \ Q.biUnion id) : ℝ) + #(Q.biUnion id) = #S := by exact_mod_cast h1
  rw [card_union_parts hd] at h2
  linarith

lemma sum_parts_le (hQ : ∀ X ∈ Q, X ⊆ S) (hd : (Q : Set (Finset E)).PairwiseDisjoint id) :
    ∑ X ∈ Q, (#X : ℝ) ≤ #S := by
  rw [← card_union_parts hd]; exact_mod_cast card_le_card (biUnion_subset.2 hQ)

lemma card_pairs_le (hQ : ∀ X ∈ Q, X ⊆ S) (hd : (Q : Set (Finset E)).PairwiseDisjoint id) {κ : ℝ}
    (hS : (#S : ℝ) ≤ ∑ X ∈ Q, (#X : ℝ) + κ * #S) (P : E → E → Prop) :
    (#{t ∈ S ×ˢ S | P t.1 t.2} : ℝ) ≤
      ∑ p ∈ Q ×ˢ Q, (#{t ∈ p.1 ×ˢ p.2 | P t.1 t.2} : ℝ) + 2 * κ * (#S : ℝ) ^ 2 := by
  set R := S \ Q.biUnion id with hR
  have h0 := card_rest hQ hd hS
  have h1 : {t ∈ S ×ˢ S | P t.1 t.2} ⊆
      ((Q ×ˢ Q).biUnion fun p => {t ∈ p.1 ×ˢ p.2 | P t.1 t.2}) ∪ (R ×ˢ S ∪ S ×ˢ R) := by
    rintro ⟨x, y⟩ ht
    obtain ⟨hxy, hp⟩ := mem_filter.1 ht
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    by_cases hx' : x ∈ Q.biUnion id
    · by_cases hy' : y ∈ Q.biUnion id
      · obtain ⟨X, hX, hx'⟩ := mem_biUnion.1 hx'
        obtain ⟨Y, hY, hy'⟩ := mem_biUnion.1 hy'
        exact mem_union_left _ (mem_biUnion.2 ⟨(X, Y), mk_mem_product hX hY,
          mem_filter.2 ⟨mk_mem_product hx' hy', hp⟩⟩)
      · exact mem_union_right _ (mem_union_right _ (mk_mem_product hx (mem_sdiff.2 ⟨hy, hy'⟩)))
    · exact mem_union_right _ (mem_union_left _ (mk_mem_product (mem_sdiff.2 ⟨hx, hx'⟩) hy))
  have h2 : #{t ∈ S ×ˢ S | P t.1 t.2} ≤
      ∑ p ∈ Q ×ˢ Q, #{t ∈ p.1 ×ˢ p.2 | P t.1 t.2} + (#R * #S + #S * #R) := by
    refine (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_biUnion_le
      ((card_union_le _ _).trans ?_)))
    rw [card_product, card_product]
  have h3 : (#{t ∈ S ×ˢ S | P t.1 t.2} : ℝ) ≤
      ∑ p ∈ Q ×ˢ Q, (#{t ∈ p.1 ×ˢ p.2 | P t.1 t.2} : ℝ) + (#R * #S + #S * #R) := by
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) #S)
  nlinarith

lemma sum_card_le_pairs (hQ : ∀ X ∈ Q, X ⊆ S) (hd : (Q : Set (Finset E)).PairwiseDisjoint id)
    {F : Finset (Finset E × Finset E)} (hF : F ⊆ Q ×ˢ Q) {P : E → E → Prop}
    (h : ∀ p ∈ F, ∀ y ∈ p.1, ∀ z ∈ p.2, P y z) :
    ∑ p ∈ F, ((#p.1 : ℝ) * #p.2) ≤ #{t ∈ S ×ˢ S | P t.1 t.2} := by
  have h1 : #(F.biUnion fun p => p.1 ×ˢ p.2) = ∑ p ∈ F, #p.1 * #p.2 := by
    rw [card_biUnion]
    · exact sum_congr rfl fun p _ => card_product _ _
    · rintro ⟨X, Y⟩ hp ⟨X', Y'⟩ hp' hne
      obtain ⟨hX, hY⟩ := mem_product.1 (hF hp)
      obtain ⟨hX', hY'⟩ := mem_product.1 (hF hp')
      change Disjoint (X ×ˢ Y) (X' ×ˢ Y')
      rw [disjoint_product]
      by_cases he : X = X'
      · right; exact hd hY hY' fun h => hne (by rw [he, show Y = Y' from h])
      · left; exact hd hX hX' he
  have h2 : (F.biUnion fun p => p.1 ×ˢ p.2) ⊆ {t ∈ S ×ˢ S | P t.1 t.2} := by
    intro t ht
    obtain ⟨p, hp, ht⟩ := mem_biUnion.1 ht
    obtain ⟨h3, h4⟩ := mem_product.1 ht
    obtain ⟨h5, h6⟩ := mem_product.1 (hF hp)
    exact mem_filter.2 ⟨mk_mem_product (hQ _ h5 h3) (hQ _ h6 h4), h p hp _ h3 _ h4⟩
  have h3 := card_le_card h2
  rw [h1] at h3
  exact_mod_cast h3

end Count

/-! ### A new point with the distances of a part -/

lemma inner_dir_eq_zero {X : Finset E} {c y : E} {k ρ : ℝ} (h1 : ∀ x ∈ X, dist x c = ρ)
    (h2 : ∀ x ∈ X, dist x y = k) {v : E} (hv : v ∈ dir X) : ⟪v, c - y⟫ = 0 := by
  have h3 : dir X ≤ (ℝ ∙ (c - y))ᗮ := by
    rw [dir, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪x - x', c - y⟫ = 0
    have e1 := h1 x hx
    have e2 := h1 x' hx'
    have e3 := h2 x hx
    have e4 := h2 x' hx'
    have e5 : dist x c = dist x' c := e1.trans e2.symm
    have e6 : dist x y = dist x' y := e3.trans e4.symm
    rw [dist_eq_iff_sq, norm_sub_sq_real, norm_sub_sq_real] at e5 e6
    simp only [inner_sub_left, inner_sub_right]
    linarith
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (h3 hv)

variable [FiniteDimensional ℝ E]

lemma exists_twin {X : Finset E} (h3 : 3 ≤ #X) (hs : Sph X) (S : Finset E) :
    ∃ z', z' ∉ S ∧ ∀ y k, (∀ x ∈ X, dist x y = k) → dist z' y = k := by
  obtain ⟨T, hTX, hT⟩ := exists_subset_card_eq h3
  obtain ⟨c0, ρ0, hc0⟩ := hs
  have hsT : Sph T := ⟨c0, ρ0, fun x hx => hc0 x (hTX hx)⟩
  have hP : Module.finrank ℝ (dir T) = 2 := by
    refine le_antisymm ?_ (two_le_finrank_dir hT.ge hsT)
    have := finrank_vectorSpan_image_finset_le ℝ (id : E → E) T (n := 2) hT
    rw [image_id] at this; exact this
  obtain ⟨x0, hx0⟩ : T.Nonempty := card_pos.1 (by omega)
  -- the center in the plane of `T`
  set c := x0 + (dir T).starProjection (c0 - x0) with hc
  have hcx : ∀ x ∈ T, x - c ∈ dir T := fun x hx => by
    have : x - c = (x - x0) - (dir T).starProjection (c0 - x0) := by rw [hc]; abel
    rw [this]
    exact sub_mem (sub_mem_dir hx hx0) (Submodule.starProjection_apply_mem _ _)
  have hcc : c0 - c ∈ (dir T)ᗮ := by
    have : c0 - c = (c0 - x0) - (dir T).starProjection (c0 - x0) := by rw [hc]; abel
    rw [this]; exact Submodule.sub_starProjection_mem_orthogonal _
  have pyth : ∀ u ∈ dir T, ∀ y, ⟪u, c - y⟫ = 0 → ‖u + c - y‖ ^ 2 = ‖u‖ ^ 2 + ‖c - y‖ ^ 2 := by
    intro u _ y h
    rw [add_sub_assoc, norm_add_sq_real, h]; ring
  have hcρ : ∀ x ∈ T, ‖x - c‖ ^ 2 = ρ0 ^ 2 - ‖c - c0‖ ^ 2 := fun x hx => by
    have h1 := pyth (x - c) (hcx x hx) c0 (by
      rw [← neg_sub c0 c, inner_neg_right, (Submodule.mem_orthogonal _ _).1 hcc _ (hcx x hx),
        neg_zero])
    rw [sub_add_cancel, ← dist_eq_norm, hc0 x (hTX hx)] at h1
    linarith
  set ρ := ‖x0 - c‖ with hρ
  have hcT : ∀ x ∈ T, dist x c = ρ := fun x hx => by
    rw [dist_eq_norm, hρ]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((hcρ x hx).trans (hcρ x0 hx0).symm)
  have hρ0 : 0 < ρ := by
    rw [hρ, norm_pos_iff, sub_ne_zero]
    intro h
    obtain ⟨x1, hx1, hne⟩ := exists_mem_ne (show 1 < #T by omega) x0
    have h1 := hcT x1 hx1
    rw [hρ, h, sub_self, norm_zero, dist_eq_zero] at h1
    exact hne (h1.trans h.symm)
  obtain ⟨z', hz', hm, hn⟩ := exists_new_circ hP c hρ0 S
  refine ⟨z', hz', fun y k hk => ?_⟩
  have h1 := inner_dir_eq_zero hcT (fun x hx => hk x (hTX hx)) hm
  have h2 := inner_dir_eq_zero hcT (fun x hx => hk x (hTX hx)) (hcx x0 hx0)
  have e1 := pyth _ hm y h1
  have e2 := pyth _ (hcx x0 hx0) y h2
  rw [sub_add_cancel] at e1 e2
  rw [← hk x0 (hTX hx0), dist_eq_norm, dist_eq_norm]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e1, e2, hn]

/-! ### Degrees -/

namespace Target

variable {τ : Target}

lemma TId.Q_of_dist {X Y Z : Finset E} (h : τ.TId X Y Z) {x z' y z : E} (hx : x ∈ X) (hy : y ∈ Y)
    (hz : z ∈ Z) (h1 : dist z' y = dist x y) (h2 : dist z' z = dist x z) : τ.Q z' y z := by
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨t, ht, e1, e2, e3⟩ := h x hx y hy z hz
  exact ⟨q, hq, t, ht, h1.trans e1, e2, by rw [dist_comm, h2, dist_comm]; exact e3⟩

lemma card_erase_pairs (S : Finset E) (z : E) (P : E → E → Prop) :
    #{t ∈ S ×ˢ S | P t.1 t.2} ≤ #{t ∈ S.erase z ×ˢ S.erase z | P t.1 t.2} + 2 * #S := by
  have h1 : {t ∈ S ×ˢ S | P t.1 t.2} ⊆ {t ∈ S.erase z ×ˢ S.erase z | P t.1 t.2} ∪
      (({z} : Finset E) ×ˢ S ∪ S ×ˢ {z}) := by
    rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_product, mem_union, mem_erase, mem_singleton] at h ⊢
    tauto
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (add_le_add_right (card_union_le _ _) _))
  rw [card_product, card_product, card_singleton] at h2
  omega

/-- The degree of every point of a maximizing set is at least that of every part. -/
lemma Ext.deg_ge {S : Finset E} (hS : τ.Ext S) {Q : Finset (Finset E)}
    (hQ : ∀ X ∈ Q, X ⊆ S ∧ 3 ≤ #X)
    (hd : (Q : Set (Finset E)).PairwiseDisjoint id) {X : Finset E} (hX : X ∈ Q) {z : E}
    (hz : z ∈ S) :
    ∑ p ∈ Q ×ˢ Q with τ.TId X p.1 p.2, ((#p.1 : ℝ) * #p.2) ≤ deg τ.Q z S + 2 * #S := by
  have hne : ∀ Y ∈ Q, Y.Nonempty := fun Y hY => card_pos.1 (by have := (hQ Y hY).2; omega)
  rcases ({p ∈ Q ×ˢ Q | τ.TId X p.1 p.2}).eq_empty_or_nonempty with he | ⟨⟨Y0, Z0⟩, hp⟩
  · rw [he, sum_empty]; positivity
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  obtain ⟨hY0, hZ0⟩ := mem_product.1 hp1
  have hsph : Sph X := by
    obtain ⟨y, hy⟩ := hne _ hY0
    obtain ⟨x0, hx0⟩ := hne _ hX
    exact ⟨y, dist x0 y, fun x hx =>
      (hp2.cd (hne _ hX) (hne _ hY0) (hne _ hZ0)).1 x hx x0 hx0 y hy y hy⟩
  obtain ⟨x0, hx0⟩ := hne _ hX
  obtain ⟨z', hz', htw⟩ := exists_twin (hQ X hX).2 hsph S
  have h1 := sum_card_le_pairs (S := S) (fun X hX => (hQ X hX).1) hd
    (filter_subset (fun p => τ.TId X p.1 p.2) (Q ×ˢ Q)) (P := τ.Q z') (by
      intro p hp y hy z hz
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hY, hZ⟩ := mem_product.1 hp1
      obtain ⟨c1, c2, -⟩ := hp2.cd (hne _ hX) (hne _ hY) (hne _ hZ)
      exact hp2.Q_of_dist hx0 hy hz (htw y _ fun x hx => c1 x hx x0 hx0 y hy y hy)
        (htw z _ fun x hx => c2 x hx x0 hx0 z hz z hz))
  have h2 := card_erase_pairs S z (τ.Q z')
  have h3 := hS.deg_le hz hz'
  unfold deg at h3 ⊢
  refine h1.trans ?_
  exact_mod_cast h2.trans (by omega)

end Target

end ErdosPurdyTriangleShapes
