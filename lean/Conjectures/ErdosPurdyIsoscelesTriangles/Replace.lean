import Conjectures.ErdosPurdyIsoscelesTriangles.Embed

/-!
# Replacing an exceptional point

Off `p` circles with a common center and the line through it, a point of a maximizing set could be
replaced by a new point of one of the circles with a gain of quadratic order.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isosceles triangle whose apex direction is perpendicular to the base points. -/
lemma tri_of_perp (b : Prop) {o a u v : E} (ha : a ≠ o) (hu : ⟪a - o, u - o⟫ = 0)
    (hv : ⟪a - o, v - o⟫ = 0) (hn : ‖u - o‖ = ‖v - o‖) (huv : u ≠ v) : Tri b a u v := by
  have ha0 : a - o ≠ 0 := sub_ne_zero.2 ha
  have hau : a ≠ u := by
    rintro rfl; exact ha0 (inner_self_eq_zero.1 hu)
  have hav : a ≠ v := by
    rintro rfl; exact ha0 (inner_self_eq_zero.1 hv)
  have hd : dist a u = dist a v := by
    rw [dist_eq_iff_sq]
    have e1 : a - u = (a - o) - (u - o) := by abel
    have e2 : a - v = (a - o) - (v - o) := by abel
    rw [e1, e2, norm_sub_sq_real (a - o), norm_sub_sq_real (a - o), hu, hv, hn]
  refine ⟨hau, hav, huv, (hasEqualSides_iff hau hav huv).2 (Or.inl hd), Or.inr fun hc => ?_⟩
  -- collinearity makes `a` a combination of `u` and `v`
  have hset : ((({a, u, v} : Finset E)) : Set E) = {a, u, v} := by simp
  rw [hset, collinear_iff_of_mem (p₀ := u) (by simp)] at hc
  obtain ⟨d, hd'⟩ := hc
  obtain ⟨r, hr⟩ := hd' a (by simp)
  obtain ⟨s, hs⟩ := hd' v (by simp)
  simp only [vadd_eq_add] at hr hs
  have hd0 : ⟪a - o, d⟫ = 0 := by
    have h1 : s • d = (v - o) - (u - o) := by rw [hs]; abel
    have h2 : s * ⟪a - o, d⟫ = 0 := by
      rw [← inner_smul_right, h1, inner_sub_right, hu, hv, sub_zero]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exfalso; apply huv; rw [hs, h3, zero_smul, zero_add]
    · exact h3
  apply ha0
  have h3 : a - o = r • d + (u - o) := by rw [hr]; abel
  have h4 : ⟪a - o, a - o⟫ = 0 := by
    calc ⟪a - o, a - o⟫ = ⟪a - o, r • d + (u - o)⟫ := by rw [← h3]
      _ = 0 := by rw [inner_add_right, inner_smul_right, hd0, hu]; simp
  exact inner_self_eq_zero.1 h4

/-- The number of ordered pairs of `S` not forming a counted triple with `z`. -/
noncomputable def bad (b : Prop) (z : E) (S : Finset E) : ℕ :=
  #{t ∈ S ×ˢ S | ¬ Tri b z t.1 t.2}

lemma deg_add_bad (b : Prop) (z : E) (S : Finset E) : deg b z S + bad b z S = #S * #S := by
  rw [deg, bad, card_filter_add_card_filter_not, card_product]

/-- In a maximizing set a point has at most as many bad pairs as any replacement. -/
lemma bad_le_of_max {b : Prop} {S : Finset E} (hmax : ∀ S' : Finset E, #S' = #S → cnt b S' ≤ cnt b S)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∉ S) : bad b z (S.erase z) ≤ bad b z' (S.erase z) := by
  have h1 : z ∉ S.erase z := notMem_erase _ _
  have h2 : z' ∉ S.erase z := fun h => hz' (mem_of_mem_erase h)
  have h3 := cnt_insert b h1
  have h4 := cnt_insert b h2
  rw [insert_erase hz] at h3
  have h5 := hmax (insert z' (S.erase z)) (by
    rw [card_insert_of_notMem h2, card_erase_of_mem hz]
    have := card_pos.2 ⟨z, hz⟩; omega)
  have h6 := deg_add_bad b z (S.erase z)
  have h7 := deg_add_bad b z' (S.erase z)
  omega

variable [FiniteDimensional ℝ E]

lemma dir_le {X : Finset E} {V : Submodule ℝ E} {o : E} (h : ∀ x ∈ X, x - o ∈ V) : dir X ≤ V := by
  rw [dir, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have : x - y = (x - o) - (y - o) := by abel
  change x - y ∈ V
  rw [this]; exact V.sub_mem (h x hx) (h y hy)

/-- A sphere meets a line in at most two points. -/
lemma card_sphere_line {X : Finset E} {W : Submodule ℝ E} (hW : Module.finrank ℝ W ≤ 1) {o : E}
    (h : ∀ x ∈ X, x - o ∈ W) (c : E) (r : ℝ) : #{x ∈ X | dist c x = r} ≤ 2 := by
  by_contra hlt
  have h1 := two_le_finrank_dir (X := {x ∈ X | dist c x = r}) (by omega)
    ⟨c, r, fun x hx => by rw [dist_comm]; exact (mem_filter.1 hx).2⟩
  have h2 := Submodule.finrank_mono (dir_le (X := {x ∈ X | dist c x = r}) (V := W) (o := o)
    fun x hx => h x (filter_subset _ _ hx))
  omega

/-- A sphere with center off the axis of a circle meets the circle in at most two points. -/
lemma card_sphere_circ {X : Finset E} {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o : E}
    {ρ : ℝ} (h : ∀ x ∈ X, OnCirc o P ρ x) {c : E} (hc : c - o ∉ Pᗮ) (r : ℝ) :
    #{x ∈ X | dist c x = r} ≤ 2 := by
  by_contra hlt
  have h1 := two_le_finrank_dir (X := {x ∈ X | dist c x = r}) (by omega)
    ⟨c, r, fun x hx => by rw [dist_comm]; exact (mem_filter.1 hx).2⟩
  have h2 := dir_le (X := {x ∈ X | dist c x = r}) (V := P) (o := o)
    fun x hx => (h x (filter_subset _ _ hx)).1
  have h3 := Submodule.eq_of_le_of_finrank_le h2 (by omega)
  have h4 : dir ({c, o} : Finset E) ⟂ dir {x ∈ X | dist c x = r} := by
    refine dir_isOrtho_of fun a ha b hb y hy y' hy' => ?_
    have hd : ∀ a ∈ ({c, o} : Finset E), dist a y = dist a y' := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · rw [(mem_filter.1 hy).2, (mem_filter.1 hy').2]
      · rw [mem_singleton.1 ha, dist_comm, dist_comm o y', dist_eq_norm, dist_eq_norm,
          (h y (filter_subset _ _ hy)).2, (h y' (filter_subset _ _ hy')).2]
    exact inner_diff_eq_zero (hd a ha) (hd b hb)
  rw [h3] at h4
  exact hc (h4 (sub_mem_dir (by simp) (by simp)))

lemma card_filter_prod_le {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop) {k : ℕ}
    (h : ∀ x ∈ X, #{y ∈ Y | R x y} ≤ k) : #{t ∈ X ×ˢ Y | R t.1 t.2} ≤ k * #X := by
  rw [card_filter_prod_eq_sum, mul_comm]
  exact sum_le_card_nsmul _ _ _ h

lemma card_filter_prod_le' {α β : Type*} (X : Finset α) (Y : Finset β) (R : α → β → Prop) {k : ℕ}
    (h : ∀ y ∈ Y, #{x ∈ X | R x y} ≤ k) : #{t ∈ X ×ˢ Y | R t.1 t.2} ≤ k * #Y := by
  refine le_trans (card_le_card_of_injOn (fun t => (t.2, t.1)) ?_ ?_)
    (card_filter_prod_le Y X (fun y x => R x y) h)
  · rintro ⟨x, y⟩ ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht ⊢
    tauto
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    tauto

/-- The three kinds of coincidence for a pair completing `z` to a counted triple. -/
lemma tri_filter_card {b : Prop} (z : E) (X Y : Finset E) {k₁ k₂ k₃ : ℕ}
    (h1 : #{t ∈ X ×ˢ Y | dist z t.1 = dist z t.2} ≤ k₁)
    (h2 : #{t ∈ X ×ˢ Y | dist t.1 z = dist t.1 t.2} ≤ k₂)
    (h3 : #{t ∈ X ×ˢ Y | dist t.2 z = dist t.2 t.1} ≤ k₃) :
    #X * #Y ≤ #{t ∈ X ×ˢ Y | ¬ Tri b z t.1 t.2} + (k₁ + k₂ + k₃) := by
  have h4 : #{t ∈ X ×ˢ Y | Tri b z t.1 t.2} ≤ k₁ + (k₂ + k₃) := by
    refine le_trans (card_le_card (t := {t ∈ X ×ˢ Y | dist z t.1 = dist z t.2} ∪
      ({t ∈ X ×ˢ Y | dist t.1 z = dist t.1 t.2} ∪ {t ∈ X ×ˢ Y | dist t.2 z = dist t.2 t.1})) ?_)
      ((card_union_le _ _).trans (Nat.add_le_add h1 ((card_union_le _ _).trans
        (Nat.add_le_add h2 h3))))
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    have := ht2.isoTriple
    simp only [mem_union, mem_filter, ht1, true_and]
    exact this
  have h5 := card_filter_add_card_filter_not (s := X ×ˢ Y) (fun t => Tri b z t.1 t.2)
  rw [card_product] at h5
  omega

/-- Pairs on the line. -/
lemma line_pairs {b : Prop} {W : Submodule ℝ E} (hW : Module.finrank ℝ W ≤ 1) {o : E}
    {L : Finset E} (hL : ∀ x ∈ L, x - o ∈ W) (z : E) :
    #L * #L ≤ #{t ∈ L ×ˢ L | ¬ Tri b z t.1 t.2} + 6 * #L := by
  have h1 := tri_filter_card (b := b) z L L
    (card_filter_prod_le L L (fun x y => dist z x = dist z y) (k := 2) fun x _ => by
      simpa only [eq_comm] using card_sphere_line hW hL z (dist z x))
    (card_filter_prod_le L L (fun x y => dist x z = dist x y) (k := 2) fun x _ => by
      simpa only [eq_comm] using card_sphere_line hW hL x (dist x z))
    (card_filter_prod_le' L L (fun x y => dist y z = dist y x) (k := 2) fun x _ => by
      simpa only [eq_comm] using card_sphere_line hW hL x (dist x z))
  omega

lemma onCirc_notMem {P : Submodule ℝ E} {o x : E} {ρ : ℝ} (hρ : 0 < ρ) (h : OnCirc o P ρ x) :
    x - o ∉ Pᗮ := fun h0 => by
  have := inner_self_eq_zero.1 (h0 _ h.1)
  rw [OnCirc, this, norm_zero] at h
  exact hρ.ne h.2

/-- Pairs on a circle on whose plane `z` has a nonzero projection. -/
lemma circ_pairs {b : Prop} {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o : E} {ρ : ℝ}
    (hρ : 0 < ρ) {C : Finset E} (hC : ∀ x ∈ C, OnCirc o P ρ x) {z : E} (hz : z - o ∉ Pᗮ) :
    #C * #C ≤ #{t ∈ C ×ˢ C | ¬ Tri b z t.1 t.2} + 6 * #C := by
  have h1 := tri_filter_card (b := b) z C C
    (card_filter_prod_le C C (fun x y => dist z x = dist z y) (k := 2) fun x _ => by
      simpa only [eq_comm] using card_sphere_circ hP hC hz (dist z x))
    (card_filter_prod_le C C (fun x y => dist x z = dist x y) (k := 2) fun x hx => by
      simpa only [eq_comm] using card_sphere_circ hP hC (onCirc_notMem hρ (hC x hx)) (dist x z))
    (card_filter_prod_le' C C (fun x y => dist y z = dist y x) (k := 2) fun x hx => by
      simpa only [eq_comm] using card_sphere_circ hP hC (onCirc_notMem hρ (hC x hx)) (dist x z))
  omega

/-- Mixed pairs of a circle and a set `M` at constant distances from the circle, where at most one
point of `M` is as far from `z` as from the circle. -/
lemma mixed_pairs {b : Prop} {P : Submodule ℝ E} (hP : Module.finrank ℝ P = 2) {o : E} {ρ : ℝ}
    {C M : Finset E} (hC : ∀ x ∈ C, OnCirc o P ρ x) {z : E} (hz : z - o ∉ Pᗮ) {R : E → ℝ}
    (hR : ∀ y ∈ M, ∀ x ∈ C, dist y x = R y) (hM : #{y ∈ M | dist y z = R y} ≤ 1) :
    #C * #M ≤ #{t ∈ C ×ˢ M | ¬ Tri b z t.1 t.2} + (4 * #M + #C) := by
  have h1 := tri_filter_card (b := b) z C M
    (card_filter_prod_le' C M (fun x y => dist z x = dist z y) (k := 2) fun y _ =>
      card_sphere_circ hP hC hz (dist z y))
    (card_filter_prod_le' C M (fun x y => dist x z = dist x y) (k := 2) fun y hy => by
      refine le_trans (card_le_card fun x hx => ?_) (card_sphere_circ hP hC hz (R y))
      obtain ⟨h2, h3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h2, by rw [dist_comm, h3, dist_comm, hR y hy x h2]⟩)
    (card_filter_prod_le C M (fun x y => dist y z = dist y x) (k := 1) fun x hx => by
      refine le_trans (card_le_card fun y hy => ?_) hM
      obtain ⟨h2, h3⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h2, by rw [h3, hR y h2 x hx]⟩)
  omega

lemma filter_swap_card (X Y : Finset E) {b : Prop} (z : E) :
    #{t ∈ X ×ˢ Y | ¬ Tri b z t.1 t.2} = #{t ∈ Y ×ˢ X | ¬ Tri b z t.1 t.2} := by
  refine card_bij (fun t _ => (t.2, t.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ht
    simp only [mem_filter, mem_product] at ht ⊢
    exact ⟨ht.1.symm, fun h => ht.2 h.rot.swap.rot.rot⟩
  · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  · rintro ⟨x, y⟩ ht
    simp only [mem_filter, mem_product] at ht
    exact ⟨(y, x), by
      simp only [mem_filter, mem_product]
      exact ⟨ht.1.symm, fun h => ht.2 h.rot.swap.rot.rot⟩, rfl⟩

end ErdosPurdyIsoscelesTriangles
