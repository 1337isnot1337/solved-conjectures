import Conjectures.ErdosPurdyTriangleShapes.Scalene

/-!
# The radii in dimension six

`radii_three`: a maximizing set that reaches the equilateral count has constant weights on each
plane, and its target is isosceles; a non-equilateral target occurs only for similarity.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {o : E} {δ : ℝ}
  {P : Fin 3 → Submodule ℝ E}

lemma gp_no_mixed_points (h : Planar τ S P o δ) (hα : 0 < τ.α) {l : ℝ} (hl : 1 < l)
    (hb : τ.β = l * τ.α) (hc : τ.γ = l ^ 2 * τ.α) {i m : Fin 3} (him : i ≠ m) {x x' y : E}
    (hx : x ∈ inP S o (P i)) (hx' : x' ∈ inP S o (P i)) (hy : y ∈ inP S o (P m))
    (hu' : wgt o x' = l ^ 3 * wgt o x) (hv : wgt o y = l * wgt o x ∨ wgt o y = l ^ 2 * wgt o x) :
    ¬ τ.Q x x' y := by
  intro hq
  refine gp_no_mixed hα hl hb hc (h.wgt_pos (mem_inP.1 hx).1) hu' hv ?_
  have h1 := Target.side_ratio hq
  rw [dist_sq_ortho (frame_inner h.frame him (mem_inP.1 hx').2 (mem_inP.1 hy).2),
    dist_sq_ortho (frame_inner h.frame him.symm (mem_inP.1 hy).2 (mem_inP.1 hx).2)] at h1
  unfold wgt; linarith

/-- Each plane carries one weight. -/
lemma const_weights (h : Planar τ S P o δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 10 ^ 8)
    (hS : 100 ≤ #S) (hl : Low τ S P o) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x x' : E} (hx : x ∈ inP S o (P i)) (hx' : x' ∈ inP S o (P i)) :
    ¬ wgt o x < wgt o x' := by
  intro hlt
  have hs : Planar.Small 3 δ := ⟨hδ, by push_cast; linarith⟩
  have hα := h.α_pos le_rfl hs (by omega)
  have hn : (100 : ℝ) ≤ #S := by exact_mod_cast hS
  have hn0 : ∀ c : ℝ, 0 ≤ c → 0 ≤ c * (#S : ℝ) := fun c hc => mul_nonneg hc (by linarith)
  have hsz : ∀ i, 333 / 1000 * (#S : ℝ) ≤ #(inP S o (P i)) := fun i => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (h.size i)
    push_cast; linarith
  have hm := h.card_le_third (hδ'.trans (by norm_num))
  set X : Fin 3 → Finset E := fun i => inP S o (P i) with hX
  set l := τ.β / τ.α with hldef
  have hgp : ∀ {u u' v w : ℝ}, τ.R u v w → τ.R u' v w → u < u' → 1 < l ∧ τ.β = l * τ.α ∧
      τ.γ = l ^ 2 * τ.α ∧ u' = l ^ 3 * u ∧ ((v = l * u ∧ w = l ^ 2 * u) ∨
        (v = l ^ 2 * u ∧ w = l * u)) := by
    intro u u' v w h1 h2 h3
    obtain ⟨l', a1, a2, a3⟩ := Target.two_completions hα h1 h2 h3
    have : l = l' := by rw [hldef, a2, mul_div_cancel_right₀ _ hα.ne']
    rw [this]; exact ⟨a1, a2, a3⟩
  obtain ⟨y0, hy0, z0, hz0, c1, c2⟩ := h.common' le_rfl hs hij hik hjk hx hx'
  obtain ⟨hl1, hb, hc, hu', -⟩ := hgp c1 c2 hlt
  have hu := h.wgt_pos (mem_inP.1 hx).1
  have hsc1 : τ.α < τ.β := by rw [hb]; nlinarith
  have hsc2 : τ.β < τ.γ := by rw [hb, hc]; nlinarith [mul_pos (by linarith : 0 < l) hα]
  set u := wgt o x
  -- the pairs which do not complete both points
  set G := {t ∈ X j ×ˢ X k | ¬ τ.R u (wgt o t.1) (wgt o t.2)} ∪
    {t ∈ X j ×ˢ X k | ¬ τ.R (wgt o x') (wgt o t.1) (wgt o t.2)}
  have hG : (#G : ℝ) ≤ 2 * δ * (#S : ℝ) ^ 2 := by
    have h1 : (#G : ℝ) ≤ _ := Nat.cast_le.2 (card_union_le _ _)
    push_cast at h1
    have := h.bad_pairs hij hik hjk hx
    have := h.bad_pairs hij hik hjk hx'
    linarith
  have hGmem : ∀ y ∈ X j, ∀ z ∈ X k, (y, z) ∉ G → (wgt o y = l * u ∧ wgt o z = l ^ 2 * u) ∨
      (wgt o y = l ^ 2 * u ∧ wgt o z = l * u) := by
    intro y hy z hz hyz
    simp only [G, mem_union, mem_filter, mem_product, hy, hz, true_and, not_or, not_not] at hyz
    exact (hgp hyz.1 hyz.2 hlt).2.2.2.2
  have hne : l * u ≠ l ^ 2 * u := by
    intro he
    have := mul_right_cancel₀ hu.ne' he
    nlinarith
  have hGprod : ∀ Y ⊆ X j, ∀ Z ⊆ X k, (∀ y ∈ Y, ∀ z ∈ Z, (y, z) ∈ G) →
      (#Y : ℝ) * #Z ≤ 2 * δ * (#S : ℝ) ^ 2 := by
    intro Y _ Z _ hYZ
    refine le_trans ?_ hG
    rw [← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.2 (card_le_card fun t ht => hYZ _ (mem_product.1 ht).1 _ (mem_product.1 ht).2)
  let F : Fin 3 → ℝ → Finset E := fun a v => {y ∈ X a | wgt o y = v}
  have hF : ∀ a v, F a v ⊆ X a := fun a v => filter_subset _ _
  have hFm : ∀ {a v y}, y ∈ F a v → wgt o y = v := fun hy => (mem_filter.1 hy).2
  have hsmall : ∀ v, (v = l * u ∨ v = l ^ 2 * u) →
      (#(F j v) : ℝ) ≤ 1 / 4000 * #S ∨ (#(F k v) : ℝ) ≤ 1 / 4000 * #S := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have h1 := hGprod (F j v) (hF _ _) (F k v) (hF _ _) (by
      intro y hy z hz
      by_contra hno
      have h1 := hGmem y (hF _ _ hy) z (hF _ _ hz) hno
      rw [hFm hy, hFm hz] at h1
      rcases h1 with h1 | h1
      · exact hne (h1.1.symm.trans h1.2)
      · exact hne (h1.2.symm.trans h1.1))
    have h2 := mul_lt_mul'' hcon.1 hcon.2 (hn0 _ (by norm_num)) (hn0 _ (by norm_num))
    nlinarith
  have hrest : ∀ {a b : Fin 3}, (a = j ∧ b = k ∨ a = k ∧ b = j) →
      (#{y ∈ X a | wgt o y ≠ l * u ∧ wgt o y ≠ l ^ 2 * u} : ℝ) ≤ 1 / 4000 * #S := by
    intro a b hab
    have key : (#{y ∈ X a | wgt o y ≠ l * u ∧ wgt o y ≠ l ^ 2 * u} : ℝ) * #(X b) ≤
        2 * δ * (#S : ℝ) ^ 2 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hGprod _ (filter_subset _ _) _ subset_rfl fun y hy z hz => ?_
        obtain ⟨hy, e1, e2⟩ := mem_filter.1 hy
        by_contra hno
        rcases hGmem y hy z hz hno with h1 | h1
        · exact e1 h1.1
        · exact e2 h1.1
      · rw [mul_comm]
        refine hGprod _ subset_rfl _ (filter_subset _ _) fun y hy z hz => ?_
        obtain ⟨hz, e1, e2⟩ := mem_filter.1 hz
        by_contra hno
        rcases hGmem y hy z hz hno with h1 | h1
        · exact e2 h1.2
        · exact e1 h1.2
    have h1 := mul_le_mul_of_nonneg_left (hsz b) (Nat.cast_nonneg (α := ℝ)
      #{y ∈ X a | wgt o y ≠ l * u ∧ wgt o y ≠ l ^ 2 * u})
    by_contra hcon
    push Not at hcon
    nlinarith
  have hcover : ∀ {a b : Fin 3}, (a = j ∧ b = k ∨ a = k ∧ b = j) → ∀ v v',
      (v = l * u ∧ v' = l ^ 2 * u ∨ v = l ^ 2 * u ∧ v' = l * u) →
      (#(F a v) : ℝ) ≤ 1 / 4000 * #S → (#{y ∈ X a | wgt o y ≠ v'} : ℝ) ≤ 1 / 2000 * #S := by
    intro a b hab v v' hv h1
    have h2 : {y ∈ X a | wgt o y ≠ v'} ⊆ F a v ∪
        {y ∈ X a | wgt o y ≠ l * u ∧ wgt o y ≠ l ^ 2 * u} := by
      intro y hy
      obtain ⟨hy, hy'⟩ := mem_filter.1 hy
      simp only [F, mem_union, mem_filter, hy, true_and]
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have h3 : (#{y ∈ X a | wgt o y ≠ v'} : ℝ) ≤ _ := Nat.cast_le.2
      ((card_le_card h2).trans (card_union_le _ _))
    push_cast at h3
    have := hrest hab
    linarith
  have hbig : ∀ {a b : Fin 3}, (a = j ∧ b = k ∨ a = k ∧ b = j) →
      (#(F a (l * u)) : ℝ) ≤ 1 / 4000 * #S → ¬ (#(F a (l ^ 2 * u)) : ℝ) ≤ 1 / 4000 * #S := by
    intro a b hab h1 h2
    have h3 : X a ⊆ F a (l * u) ∪ {y ∈ X a | wgt o y ≠ l * u} := by
      intro y hy
      simp only [F, mem_union, mem_filter, hy, true_and]
      tauto
    have h4 : (#(X a) : ℝ) ≤ _ := Nat.cast_le.2 ((card_le_card h3).trans (card_union_le _ _))
    push_cast at h4
    have h5 := hcover hab (l ^ 2 * u) (l * u) (Or.inr ⟨rfl, rfl⟩) h2
    have := hsz a
    linarith
  -- the typical weights
  have hjk1 : (j = j ∧ k = k ∨ j = k ∧ k = j) := Or.inl ⟨rfl, rfl⟩
  have hkj1 : (k = j ∧ j = k ∨ k = k ∧ j = j) := Or.inr ⟨rfl, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ, ∀ m, m ≠ i →
      (#{y ∈ X m | wgt o y ≠ p m} : ℝ) ≤ 1 / 2000 * #S := by
    have hm3 : ∀ m, m ≠ i → m = j ∨ m = k := by
      intro m hm
      revert hij hik hjk hm
      clear * -
      revert i j k m
      decide
    have mk : ∀ a b, (#{y ∈ X j | wgt o y ≠ a} : ℝ) ≤ 1 / 2000 * #S →
        (#{y ∈ X k | wgt o y ≠ b} : ℝ) ≤ 1 / 2000 * #S → ∃ p : Fin 3 → ℝ, ∀ m, m ≠ i →
        (#{y ∈ X m | wgt o y ≠ p m} : ℝ) ≤ 1 / 2000 * #S := by
      intro a b ha hb
      refine ⟨fun m => if m = j then a else b, fun m hm => ?_⟩
      rcases hm3 m hm with rfl | rfl
      · simpa using ha
      · simpa [hjk.symm] using hb
    rcases hsmall _ (Or.inl rfl) with h1 | h1 <;> rcases hsmall _ (Or.inr rfl) with h2 | h2
    · exact absurd h2 (hbig hjk1 h1)
    · exact mk _ _ (hcover hjk1 _ _ (Or.inl ⟨rfl, rfl⟩) h1) (hcover hkj1 _ _ (Or.inr ⟨rfl, rfl⟩) h2)
    · exact mk _ _ (hcover hjk1 _ _ (Or.inr ⟨rfl, rfl⟩) h2) (hcover hkj1 _ _ (Or.inl ⟨rfl, rfl⟩) h1)
    · exact absurd h2 (hbig hkj1 h1)
  -- typical weights match every pair of weights in the `i`-th plane
  have htyp : ∀ a ∈ X i, ∀ a' ∈ X i, wgt o a < wgt o a' → wgt o a' = l ^ 3 * wgt o a ∧
      (p j = l * wgt o a ∨ p j = l ^ 2 * wgt o a) ∧ (p k = l * wgt o a ∨ p k = l ^ 2 * wgt o a) := by
    intro a ha a' ha' haa
    set B := {y ∈ X j | wgt o y ≠ p j} ×ˢ X k ∪ X j ×ˢ {y ∈ X k | wgt o y ≠ p k}
    have hB : (#B : ℝ) ≤ 1 / 2000 * #S * (334 / 1000 * #S) + 334 / 1000 * #S * (1 / 2000 * #S) := by
      have h1 : (#B : ℝ) ≤ _ := Nat.cast_le.2 (card_union_le _ _)
      rw [card_product, card_product] at h1
      push_cast at h1
      refine h1.trans (add_le_add ?_ ?_)
      · exact mul_le_mul (hp j hij.symm) (hm k) (Nat.cast_nonneg _) (hn0 _ (by norm_num))
      · exact mul_le_mul (hm j) (hp k hik.symm) (Nat.cast_nonneg _) (hn0 _ (by norm_num))
    obtain ⟨y, hy, z, hz, hyz, d1, d2⟩ := h.common hij hik hjk ha ha' B (by
      have h1 := mul_le_mul (hsz j) (hsz k) (hn0 _ (by norm_num)) (Nat.cast_nonneg _)
      have : (0 : ℝ) < (#S : ℝ) ^ 2 := pow_pos (by linarith) 2
      refine lt_of_lt_of_le ?_ h1
      nlinarith)
    have hy' : y ∈ X j := hy
    have hz' : z ∈ X k := hz
    simp only [B, mem_union, mem_filter, mem_product, hy', hz', true_and, and_true, not_or,
      not_not] at hyz
    obtain ⟨-, -, -, e1, e2⟩ := hgp d1 d2 haa
    rw [hyz.1, hyz.2] at e2
    refine ⟨e1, ?_, ?_⟩ <;> tauto
  refine hl.not_small h (hδ'.trans (by norm_num)) hS (scalene_small h (hδ'.trans (by norm_num)) hS
    hsc1 hsc2 i p (fun m hm => (hp m hm).trans (by linarith)) ?_)
  intro m hm a ha a' ha' y hy hyp hq
  have hpm : ∀ v, (p j = l * v ∨ p j = l ^ 2 * v) ∧ (p k = l * v ∨ p k = l ^ 2 * v) →
      wgt o y = l * v ∨ wgt o y = l ^ 2 * v := by
    intro v hv
    have hm3 : m = j ∨ m = k := by
      revert hij hik hjk hm
      clear * -
      revert i j k m
      decide
    rw [hyp]
    rcases hm3 with rfl | rfl
    · exact hv.1
    · exact hv.2
  rcases lt_trichotomy (wgt o a) (wgt o a') with hw | hw | hw
  · obtain ⟨e1, e2⟩ := htyp a ha a' ha' hw
    exact gp_no_mixed_points h hα hl1 hb hc hm.symm ha ha' hy e1 (hpm _ e2) hq
  · refine Target.scalene_ne hsc1 hsc2 hq ?_
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero,
      dist_sq_ortho (frame_inner h.frame hm.symm (mem_inP.1 ha').2 (mem_inP.1 hy).2),
      dist_sq_ortho (frame_inner h.frame hm (mem_inP.1 hy).2 (mem_inP.1 ha).2)]
    unfold wgt at hw; linarith
  · obtain ⟨e1, e2⟩ := htyp a' ha' a ha hw
    exact gp_no_mixed_points h hα hl1 hb hc hm.symm ha' ha hy e1 (hpm _ e2) (τ.isSym.swap hq)

end ErdosPurdyTriangleShapes
