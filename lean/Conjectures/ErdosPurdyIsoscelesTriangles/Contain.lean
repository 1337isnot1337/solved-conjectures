import Conjectures.ErdosPurdyIsoscelesTriangles.Replace

/-!
# Exact containment of maximizing sets

A maximizing set that is concentrated on circles with a common center and the line through it has
no other points.  In even dimension the line space is `⊥`, so the line is the center alone.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Circles about `o` in pairwise orthogonal planes, and a line space (possibly `⊥`)
perpendicular to them that contains every direction perpendicular to all the planes. -/
structure Arr {p : ℕ} (P : Fin p → Submodule ℝ E) (W : Submodule ℝ E) (ρ : Fin p → ℝ) : Prop where
  frame : IsFrame P
  fin : Module.finrank ℝ W ≤ 1
  perp : ∀ l, P l ⟂ W
  span : ∀ U : Submodule ℝ E, (∀ l, U ⟂ P l) → U ≤ W
  pos : ∀ l, 0 < ρ l
  radii : ∀ l m k, l ≠ m → l ≠ k → m ≠ k → ρ l = ρ m ∨ ρ l = ρ k ∨ ρ m = ρ k
  line : W = ⊥ ∨ ∀ l m, ρ l = ρ m

/-- The points of `S` neither on one of the circles nor on the line. -/
noncomputable def junk {p : ℕ} (S : Finset E) (o : E) (P : Fin p → Submodule ℝ E)
    (W : Submodule ℝ E) (ρ : Fin p → ℝ) : Finset E :=
  {x ∈ S | ¬ ((∃ l, OnCirc o (P l) (ρ l) x) ∨ x - o ∈ W)}

lemma inner_zero {U V : Submodule ℝ E} (h : U ⟂ V) {x y : E} (hx : x ∈ U) (hy : y ∈ V) :
    ⟪x, y⟫ = 0 := h.inner_eq hx hy

variable [FiniteDimensional ℝ E] {p : ℕ} {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E}
  {ρ : Fin p → ℝ}

lemma Arr.mem_plane (h : Arr P W ρ) {x : E} {l : Fin p} (h1 : ∀ k, k ≠ l → x ∈ (P k)ᗮ)
    (h2 : x ∈ Wᗮ) : x ∈ P l := by
  set y := x - (P l).starProjection x with hy
  have hpr : (P l).starProjection x ∈ P l := Submodule.starProjection_apply_mem _ _
  have h3 : (ℝ ∙ y) ≤ W := h.span _ fun k => by
    rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]
    by_cases hk : k = l
    · subst hk; exact Submodule.sub_starProjection_mem_orthogonal _
    · exact Submodule.sub_mem _ (h1 k hk) (h.frame.ortho _ _ (Ne.symm hk) hpr)
  have h4 : y ∈ W := h3 (Submodule.mem_span_singleton_self _)
  have h5 : y ∈ Wᗮ := Submodule.sub_mem _ h2 (h.perp l hpr)
  have h6 : y = 0 := inner_self_eq_zero.1 (h5 _ h4)
  rw [hy, sub_eq_zero] at h6
  rw [h6]; exact hpr

lemma OnCirc.ne_center {o x : E} {Q : Submodule ℝ E} {r : ℝ} (hr : 0 < r) (h : OnCirc o Q r x) :
    x ≠ o := by
  rintro rfl
  have := h.2
  rw [sub_self, norm_zero] at this
  exact hr.ne this

lemma Arr.circ_disjoint (h : Arr P W ρ) (o : E) (S : Finset E) {l m : Fin p} (hlm : l ≠ m) :
    Disjoint (circ S o (P l) (ρ l)) (circ S o (P m) (ρ m)) := by
  rw [disjoint_left]
  intro x hx hx'
  have h1 := (mem_filter.1 hx).2
  have h2 := (mem_filter.1 hx').2
  exact h1.ne_center (h.pos l) (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero (h.frame.ortho l m hlm) h1.1 h2.1)))

lemma Arr.circ_lin_disjoint (h : Arr P W ρ) (o : E) (S : Finset E) (l : Fin p) :
    Disjoint (circ S o (P l) (ρ l)) (lin S o W) := by
  rw [disjoint_left]
  intro x hx hx'
  have h1 := (mem_filter.1 hx).2
  exact h1.ne_center (h.pos l) (sub_eq_zero.1 (inner_self_eq_zero.1
    (inner_zero (h.perp l) h1.1 (mem_filter.1 hx').2)))

/-- Pairs of core points that form a triangle with a point of the circle `l`. -/
lemma Arr.tri_circ (h : Arr P W ρ) (b : Prop) {o z x y : E} {l i k : Fin p}
    (hz : OnCirc o (P l) (ρ l) z) (hx : OnCirc o (P i) (ρ i) x) (hy : OnCirc o (P k) (ρ k) y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) (hik : ¬ (i = l ∧ k = l)) : Tri b z x y := by
  have hP := h.frame.ortho
  by_cases h1 : i = k
  · subst h1
    have hil : l ≠ i := fun h2 => hik ⟨h2.symm, h2.symm⟩
    exact tri_of_perp b (hz.ne_center (h.pos _)) (inner_zero (hP _ _ hil) hz.1 hx.1)
      (inner_zero (hP _ _ hil) hz.1 hy.1) (hx.2.trans hy.2.symm) hxy
  · by_cases h2 : i = l
    · subst h2
      have := tri_of_perp b (hy.ne_center (h.pos _)) (inner_zero (hP _ _ (Ne.symm h1)) hy.1 hz.1)
        (inner_zero (hP _ _ (Ne.symm h1)) hy.1 hx.1) (hz.2.trans hx.2.symm) hzx
      exact this.rot
    · by_cases h3 : k = l
      · subst h3
        have := tri_of_perp b (hx.ne_center (h.pos _)) (inner_zero (hP _ _ h1) hx.1 hz.1)
          (inner_zero (hP _ _ h1) hx.1 hy.1) (hz.2.trans hy.2.symm) hzy
        exact this.swap
      · rcases h.radii l i k (Ne.symm h2) (Ne.symm h3) h1 with h4 | h4 | h4
        · have := tri_of_perp b (hy.ne_center (h.pos _)) (inner_zero (hP _ _ h3) hy.1 hz.1)
            (inner_zero (hP _ _ (Ne.symm h1)) hy.1 hx.1) (by rw [hz.2, hx.2, h4]) hzx
          exact this.rot
        · have := tri_of_perp b (hx.ne_center (h.pos _)) (inner_zero (hP _ _ h2) hx.1 hz.1)
            (inner_zero (hP _ _ h1) hx.1 hy.1) (by rw [hz.2, hy.2, h4]) hzy
          exact this.swap
        · exact tri_of_perp b (hz.ne_center (h.pos _))
            (inner_zero (hP _ _ (Ne.symm h2)) hz.1 hx.1)
            (inner_zero (hP _ _ (Ne.symm h3)) hz.1 hy.1) (by rw [hx.2, hy.2, h4]) hxy

/-- Two circle points and a noncentral line point. -/
lemma Arr.tri_line (h : Arr P W ρ) (b : Prop) {o z x y : E} {l i : Fin p}
    (hz : OnCirc o (P l) (ρ l) z) (hx : OnCirc o (P i) (ρ i) x) (hy : y - o ∈ W) (hyo : y ≠ o)
    (hzx : z ≠ x) : Tri b y z x := by
  rcases h.line with hW | hr
  · rw [hW, Submodule.mem_bot, sub_eq_zero] at hy; exact absurd hy hyo
  · exact tri_of_perp b hyo (inner_zero (h.perp l).symm hy hz.1)
      (inner_zero (h.perp i).symm hy hx.1) (by rw [hz.2, hx.2, hr l i]) hzx

/-- A new point of a circle has few bad pairs. -/
lemma Arr.bad_new (h : Arr P W ρ) (b : Prop) {o z : E} {S S0 : Finset E} (hS0 : S0 ⊆ S)
    (hz : z ∉ S) {l : Fin p} (hzl : OnCirc o (P l) (ρ l) z) :
    bad b z S0 ≤ #(circ S o (P l) (ρ l)) * #(circ S o (P l) (ρ l)) + #(lin S o W) * #(lin S o W) +
      2 * #(junk S o P W ρ) * #S + 3 * #S := by
  set C := circ S o (P l) (ρ l)
  set L := lin S o W
  set K := junk S o P W ρ
  have hsub : {t ∈ S0 ×ˢ S0 | ¬ Tri b z t.1 t.2} ⊆ C ×ˢ C ∪ (L ×ˢ L ∪ (K ×ˢ S ∪ (S ×ˢ K ∪
      (({o} : Finset E) ×ˢ S ∪ (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x)))))) := by
    rintro ⟨x, y⟩ ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨hx, hy⟩ := mem_product.1 h1
    replace hx := hS0 hx
    replace hy := hS0 hy
    dsimp only at hx hy h2
    by_contra hno
    simp only [mem_union, mem_product, mem_singleton, mem_image, Prod.mk.injEq, not_or, not_and,
      not_exists] at hno
    obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hno
    have hxo : x ≠ o := fun h => n5 h hy
    have hyo : y ≠ o := n6 hx
    have hxy : x ≠ y := fun h => n7 x hx rfl h
    have hzx : z ≠ x := by rintro rfl; exact hz hx
    have hzy : z ≠ y := by rintro rfl; exact hz hy
    have hxc : (∃ l, OnCirc o (P l) (ρ l) x) ∨ x - o ∈ W := by
      by_contra h3; exact n3 (mem_filter.2 ⟨hx, h3⟩) hy
    have hyc : (∃ l, OnCirc o (P l) (ρ l) y) ∨ y - o ∈ W := by
      by_contra h3; exact n4 hx (mem_filter.2 ⟨hy, h3⟩)
    rcases hxc with ⟨i, hi⟩ | hxW
    · rcases hyc with ⟨k, hk⟩ | hyW
      · refine h2 (h.tri_circ b hzl hi hk hzx hzy hxy ?_)
        rintro ⟨rfl, rfl⟩
        exact n1 (mem_filter.2 ⟨hx, hi⟩) (mem_filter.2 ⟨hy, hk⟩)
      · exact h2 (h.tri_line b hzl hi hyW hyo hzx).rot
    · rcases hyc with ⟨k, hk⟩ | hyW
      · exact h2 (h.tri_line b hzl hk hxW hxo hzy).swap
      · exact n2 (mem_filter.2 ⟨hx, hxW⟩) (mem_filter.2 ⟨hy, hyW⟩)
  have h1 := card_le_card hsub
  have u1 := card_union_le (C ×ˢ C) (L ×ˢ L ∪ (K ×ˢ S ∪ (S ×ˢ K ∪
      (({o} : Finset E) ×ˢ S ∪ (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x))))))
  have u2 := card_union_le (L ×ˢ L) (K ×ˢ S ∪ (S ×ˢ K ∪
      (({o} : Finset E) ×ˢ S ∪ (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x)))))
  have u3 := card_union_le (K ×ˢ S) (S ×ˢ K ∪
      (({o} : Finset E) ×ˢ S ∪ (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x))))
  have u4 := card_union_le (S ×ˢ K)
      (({o} : Finset E) ×ˢ S ∪ (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x)))
  have u5 := card_union_le (({o} : Finset E) ×ˢ S)
      (S ×ˢ ({o} : Finset E) ∪ S.image fun x => (x, x))
  have u6 := card_union_le (S ×ˢ ({o} : Finset E)) (S.image fun x => (x, x))
  have u7 : #(S.image fun x => (x, x)) ≤ #S := card_image_le
  rw [card_product, card_singleton] at u5 u6
  rw [card_product] at u1 u2 u3 u4
  have e : 2 * #K * #S = #K * #S + #S * #K := by ring
  unfold bad
  omega

lemma bad_ge (b : Prop) (z : E) {S A₁ A₂ A₃ : Finset E} (h1 : A₁ ⊆ S) (h2 : A₂ ⊆ S) (h3 : A₃ ⊆ S)
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃) :
    #{t ∈ A₁ ×ˢ A₁ | ¬ Tri b z t.1 t.2} + #{t ∈ A₂ ×ˢ A₂ | ¬ Tri b z t.1 t.2} +
      #{t ∈ A₃ ×ˢ A₃ | ¬ Tri b z t.1 t.2} + #{t ∈ A₁ ×ˢ A₂ | ¬ Tri b z t.1 t.2} +
      #{t ∈ A₂ ×ˢ A₁ | ¬ Tri b z t.1 t.2} ≤ bad b z S := by
  have hU : A₁ ∪ (A₂ ∪ A₃) ⊆ S := union_subset h1 (union_subset h2 h3)
  have h4 : #{t ∈ (A₁ ∪ (A₂ ∪ A₃)) ×ˢ (A₁ ∪ (A₂ ∪ A₃)) | ¬ Tri b z t.1 t.2} ≤ bad b z S :=
    card_le_card (filter_subset_filter _ (product_subset_product hU hU))
  refine le_trans ?_ h4
  have hd : Disjoint A₁ (A₂ ∪ A₃) := disjoint_union_right.2 ⟨h12, h13⟩
  have e : ∀ X Y : Finset E, #{t ∈ X ×ˢ Y | ¬ Tri b z t.1 t.2} =
      ∑ x ∈ X, ∑ y ∈ Y, if ¬ Tri b z x y then 1 else 0 := fun X Y => by
    rw [card_filter, sum_product]
  simp only [e, sum_union hd, sum_union h23, sum_add_distrib]
  omega

theorem Arr.contain (h : Arr P W ρ) {b : Prop} {o : E} {S : Finset E}
    (hmax : ∀ S' : Finset E, #S' = #S → cnt b S' ≤ cnt b S)
    (H1 : ∀ l k, l ≠ k → 2 * #(junk S o P W ρ) * #S + 40 * #S <
      #(circ S o (P k) (ρ k)) * #(circ S o (P k) (ρ k)))
    (H2 : ∀ l, (Module.finrank ℝ W = 1 ∧ 2 * #(junk S o P W ρ) * #S + 40 * #S <
        2 * (#(circ S o (P l) (ρ l)) * #(lin S o W))) ∨
      (W = ⊥ ∧ ∃ m, m ≠ l ∧ 2 * #(junk S o P W ρ) * #S + 40 * #S <
        2 * (#(circ S o (P l) (ρ l)) * #(circ S o (P m) (ρ m))))) :
    ∀ z ∈ S, (∃ l, OnCirc o (P l) (ρ l) z) ∨ z - o ∈ W := by
  intro z hz
  by_contra hzc
  have hzW : z - o ∉ W := fun h1 => hzc (Or.inr h1)
  have hzC : ∀ l, ¬ OnCirc o (P l) (ρ l) z := fun l h1 => hzc (Or.inl ⟨l, h1⟩)
  obtain ⟨l, hl⟩ : ∃ l, z - o ∉ (P l)ᗮ := by
    by_contra hall
    push Not at hall
    refine hzW (h.span (ℝ ∙ (z - o)) (fun l => ?_) (Submodule.mem_span_singleton_self _))
    rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]; exact hall l
  obtain ⟨z', hz'S, hz'⟩ := exists_new_circ (h.frame.two l) o (h.pos l) S
  have hbad := bad_le_of_max hmax hz hz'S
  have hnew := h.bad_new b (erase_subset z S) hz'S hz'
  have hCsub : ∀ k, circ S o (P k) (ρ k) ⊆ S.erase z := fun k x hx =>
    mem_erase.2 ⟨by rintro rfl; exact hzC k (mem_filter.1 hx).2, (mem_filter.1 hx).1⟩
  have hLsub : lin S o W ⊆ S.erase z := fun x hx =>
    mem_erase.2 ⟨by rintro rfl; exact hzW (mem_filter.1 hx).2, (mem_filter.1 hx).1⟩
  have hCn : ∀ k, #(circ S o (P k) (ρ k)) ≤ #S := fun k => card_filter_le _ _
  have hLn : #(lin S o W) ≤ #S := card_filter_le _ _
  have hC : ∀ k, ∀ x ∈ circ S o (P k) (ρ k), OnCirc o (P k) (ρ k) x := fun k x hx =>
    (mem_filter.1 hx).2
  have hL : ∀ x ∈ lin S o W, x - o ∈ W := fun x hx => (mem_filter.1 hx).2
  have hcl := circ_pairs (b := b) (h.frame.two l) (h.pos l) (hC l) hl
  have hll := line_pairs (b := b) h.fin hL z
  by_cases hother : ∃ k, k ≠ l ∧ z - o ∉ (P k)ᗮ
  · obtain ⟨k, hkl, hk⟩ := hother
    have hck := circ_pairs (b := b) (h.frame.two k) (h.pos k) (hC k) hk
    have hge := bad_ge b z (hCsub l) (hCsub k) hLsub (h.circ_disjoint o S (Ne.symm hkl))
      (h.circ_lin_disjoint o S l) (h.circ_lin_disjoint o S k)
    have h1 := H1 l k (Ne.symm hkl)
    have := hCn l
    have := hCn k
    omega
  · push Not at hother
    -- `z - o` has no other projection
    have hin : z - o ∈ Wᗮ → z - o ∈ P l := fun h1 => h.mem_plane hother h1
    have hR : ∀ (Q : Submodule ℝ E), P l ⟂ Q → ∀ y : E, y - o ∈ Q →
        ∀ x ∈ circ S o (P l) (ρ l), dist y x = √(‖y - o‖ ^ 2 + ρ l ^ 2) := by
      intro Q hQ y hy x hx
      have h1 := pyth_sq hQ.symm hy (hC l x hx).1
      rw [(hC l x hx).2] at h1
      rw [dist_eq_norm, ← h1, Real.sqrt_sq (norm_nonneg _)]
    -- a point of a perpendicular space cannot be as far from `z` as from the circle
    have hnever : ∀ (Q : Submodule ℝ E), P l ⟂ Q → ∀ y : E, y - o ∈ Q → z - o ∈ P l →
        dist y z ≠ √(‖y - o‖ ^ 2 + ρ l ^ 2) := by
      intro Q hQ y hy hzl hd
      have h1 := pyth_sq hQ.symm hy hzl
      rw [← dist_eq_norm, hd, Real.sq_sqrt (by positivity)] at h1
      exact hzC l ⟨hzl, ((sq_eq_sq₀ (h.pos l).le (norm_nonneg _)).1 (by linarith)).symm⟩
    rcases H2 l with ⟨hW1, h2⟩ | ⟨hW0, m, hml, h2⟩
    · have hM : #{y ∈ lin S o W | dist y z = √(‖y - o‖ ^ 2 + ρ l ^ 2)} ≤ 1 := by
        rw [card_le_one]
        intro y hy y' hy'
        obtain ⟨hyL, hyd⟩ := mem_filter.1 hy
        obtain ⟨hyL', hyd'⟩ := mem_filter.1 hy'
        by_contra hne
        have e1 : ∀ y : E, dist y z = √(‖y - o‖ ^ 2 + ρ l ^ 2) →
            2 * ⟪y - o, z - o⟫ = ‖z - o‖ ^ 2 - ρ l ^ 2 := by
          intro y hd
          have h3 : dist y z ^ 2 = ‖y - o‖ ^ 2 + ρ l ^ 2 := by
            rw [hd, Real.sq_sqrt (by positivity)]
          have h4 : y - z = (y - o) - (z - o) := by abel
          rw [dist_eq_norm, h4, norm_sub_sq_real (y - o)] at h3
          linarith
        have h3 : ⟪y - y', z - o⟫ = 0 := by
          have h4 : y - y' = (y - o) - (y' - o) := by abel
          rw [h4, inner_sub_left]
          linarith [e1 y hyd, e1 y' hyd']
        have hyW : y - y' ∈ W := by
          have h4 : y - y' = (y - o) - (y' - o) := by abel
          rw [h4]; exact W.sub_mem (hL y hyL) (hL y' hyL')
        have hsp : (ℝ ∙ (y - y')) = W := Submodule.eq_of_le_of_finrank_le
          ((Submodule.span_singleton_le_iff_mem _ _).2 hyW)
          (by rw [hW1, finrank_span_singleton (sub_ne_zero.2 hne)])
        have hzl := hin (by
          rw [← hsp, Submodule.mem_orthogonal_singleton_iff_inner_right]; exact h3)
        exact hnever W (h.perp l) y (hL y hyL) hzl hyd
      have hmx := mixed_pairs (b := b) (h.frame.two l) (hC l) hl
        (fun y hy => hR W (h.perp l) y (hL y hy)) hM
      have hsw := filter_swap_card (b := b) (circ S o (P l) (ρ l)) (lin S o W) z
      have hge := bad_ge b z (hCsub l) hLsub (empty_subset _) (h.circ_lin_disjoint o S l)
        (disjoint_empty_right _) (disjoint_empty_right _)
      have := hCn l
      omega
    · have hlm := h.frame.ortho l m (Ne.symm hml)
      have hzl := hin (by rw [hW0, Submodule.bot_orthogonal_eq_top]; trivial)
      have hM : #{y ∈ circ S o (P m) (ρ m) | dist y z = √(‖y - o‖ ^ 2 + ρ l ^ 2)} ≤ 1 := by
        rw [card_le_one]
        intro y hy
        obtain ⟨hyL, hyd⟩ := mem_filter.1 hy
        exact absurd hyd (hnever (P m) hlm y (hC m y hyL).1 hzl)
      have hmx := mixed_pairs (b := b) (h.frame.two l) (hC l) hl
        (fun y hy => hR (P m) hlm y (hC m y hy).1) hM
      have hsw := filter_swap_card (b := b) (circ S o (P l) (ρ l)) (circ S o (P m) (ρ m)) z
      have hge := bad_ge b z (hCsub l) (hCsub m) hLsub (h.circ_disjoint o S (Ne.symm hml))
        (h.circ_lin_disjoint o S l) (h.circ_lin_disjoint o S m)
      have := hCn l
      have := hCn m
      omega

end ErdosPurdyIsoscelesTriangles
