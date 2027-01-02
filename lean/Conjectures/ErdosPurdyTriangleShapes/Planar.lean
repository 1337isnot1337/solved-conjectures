import Conjectures.ErdosPurdyTriangleShapes.Points

/-!
# Maximizing sets are planar configurations

`planar_exists` is the output of the partition argument.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {τ : Target} {S : Finset E} {Q : Finset (Finset E)} {κ δ₁ : ℝ} {r : ℕ}
  {P : Fin r → Submodule ℝ E} {o : E}

lemma span_ortho {z : E} {U : Submodule ℝ E} (h : z ∈ Uᗮ) : (ℝ ∙ z) ⟂ U := by
  rw [Submodule.isOrtho_iff_le, Submodule.span_singleton_le_iff_mem]; exact h

lemma mem_plane_of_card (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) (hP : IsFrame P) {z : E}
    (h : r - 1 ≤ #{l : Fin r | z ∈ (P l)ᗮ}) :
    z = 0 ∨ z ≠ 0 ∧ ∃ i, z ∈ P i ∧ ∀ l, z ∈ (P l)ᗮ ↔ l ≠ i := by
  by_cases hall : ∀ l, z ∈ (P l)ᗮ
  · left
    have := hP.eq_bot_of_ortho (D := ⊤) (U := ℝ ∙ z) (by omega) (fun _ => le_top)
      (by rw [finrank_top, hE]) le_top fun m => span_ortho (hall m)
    exact (Submodule.span_singleton_eq_bot).1 this
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hother : ∀ l, l ≠ i → z ∈ (P l)ᗮ := by
      intro l hl
      by_contra hno
      have h1 : ({l : Fin r | z ∈ (P l)ᗮ} : Finset (Fin r)) ⊆ (univ.erase i).erase l := by
        intro m hm
        have := (mem_filter.1 hm).2
        simp only [mem_erase, mem_univ, and_true]
        exact ⟨fun h => hno (h ▸ this), fun h => hi (h ▸ this)⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (mem_erase.2 ⟨hl, mem_univ _⟩), card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin] at h2
      omega
    refine ⟨fun h0 => hi (h0 ▸ zero_mem _), i, ?_, fun l => ⟨fun h1 h2 => hi (h2 ▸ h1), hother l⟩⟩
    have := hP.le_of_ortho (D := ⊤) (U := ℝ ∙ z) (fun _ => le_top)
      (by rw [finrank_top, hE]) le_top i fun m hm => span_ortho (hother m hm)
    exact this (Submodule.mem_span_singleton_self z)

/-- The parts of a class lie in the corresponding plane, away from the center. -/
lemma part_in_plane (hE : Module.finrank ℝ E = 2 * r) (hr : 3 ≤ r) (hP : IsFrame P)
    (h3 : ∀ X ∈ Q, 3 ≤ #X) (hS : ∀ z ∈ S, r - 1 ≤ #{l : Fin r | z - o ∈ (P l)ᗮ}) {l : Fin r}
    {Y : Finset E} (hYS : Y ⊆ S) (hYQ : Y ∈ Q) (hY : dir Y = P l) (hse : Se o Y) :
    ∀ y ∈ Y, y ≠ o ∧ y - o ∈ P l := by
  have hdisj : ∀ u : E, u ∈ P l → u ∈ (P l)ᗮ → u = 0 := fun u h1 h2 =>
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 u h1)
  have hcases : ∀ y ∈ Y, y - o ∈ (P l)ᗮ ∨ (y ≠ o ∧ y - o ∈ P l) := by
    intro y hy
    rcases mem_plane_of_card hr hE hP (hS y (hYS hy)) with h1 | ⟨h1, i, h2, h3⟩
    · left; rw [h1]; exact zero_mem _
    · by_cases hi : l = i
      · right; exact ⟨sub_ne_zero.1 h1, hi ▸ h2⟩
      · left; exact (h3 l).2 hi
  intro y hy
  refine (hcases y hy).resolve_left fun hyo => ?_
  obtain ⟨y', hy', hne⟩ := exists_mem_ne (show 1 < #Y by have := h3 Y hYQ; omega) y
  have hd : y' - y ∈ P l := hY ▸ sub_mem_dir hy' hy
  rcases hcases y' hy' with h1 | ⟨h0, h1⟩
  · have h2 : y' - y ∈ (P l)ᗮ := by
      have : y' - y = (y' - o) - (y - o) := by abel
      rw [this]; exact sub_mem h1 hyo
    exact hne (sub_eq_zero.1 (hdisj _ hd h2))
  · have h2 : y - o ∈ P l := by
      have : y - o = (y' - o) - (y' - y) := by abel
      rw [this]; exact sub_mem h1 hd
    have h4 := hdisj _ h2 hyo
    have h5 := hse y hy y' hy'
    rw [dist_eq_norm, norm_sub_rev, h4, norm_zero, dist_eq_norm, norm_sub_rev] at h5
    exact h0 (sub_eq_zero.1 (norm_eq_zero.1 h5.symm))

theorem Good.planar (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) (h : Good τ S Q (dens r) κ)
    (hP : IsFrame P) (hc : ∀ l, 1 / (r : ℝ) - δ₁ ≤ ∑ Y ∈ Good.gcls Q (P l) o, wt S Y)
    (hδ : 0 ≤ δ₁) (hκδ : κ ≤ δ₁) (h4 : (r : ℝ) ^ 4 * δ₁ ≤ 1 / 100) (hS2 : 2 ≤ #S) :
    Planar τ S P o (6 * r ^ 2 * δ₁) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨n1, n2, n3⟩ := dens_num hr hδ hκδ h4
  have hw := wt_nonneg S
  have hn : (0 : ℝ) < #S := by exact_mod_cast (show 0 < #S by omega)
  have hperp := fun z hz => h.card_perp hr hP hc hδ n1 (z := z) hz
  have hpart : ∀ l, ∀ Y ∈ Good.gcls Q (P l) o, ∀ y ∈ Y, y ∈ S ∧ y ≠ o ∧ y - o ∈ P l := by
    intro l Y hY y hy
    obtain ⟨hYQ, h1, h2⟩ := mem_filter.1 hY
    exact ⟨h.sub Y hYQ hy, part_in_plane hE hr hP h.three hperp (h.sub Y hYQ) hYQ h1 h2 y hy⟩
  -- a visible pair from every point
  have hpair : ∀ z ∈ S, ∃ l m, l ≠ m ∧ z - o ∈ (P l)ᗮ ∧ z - o ∈ (P m)ᗮ ∧ ∃ y w, y ≠ o ∧ w ≠ o ∧
      y - o ∈ P l ∧ w - o ∈ P m ∧ τ.Q z y w := by
    intro z hz
    have h1 := h.vis_good hr hP hc hδ hz
    obtain ⟨⟨Y, Z⟩, hp⟩ : ({p ∈ Good.good Q P o ×ˢ Good.good Q P o | τ.TId {z} p.1 p.2}).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.1 he, sum_empty] at h1
      linarith
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hY, hZ⟩ := mem_product.1 hp1
    obtain ⟨hYQ, l, a1, a2⟩ := Good.mem_good.1 hY
    obtain ⟨hZQ, m, b1, b2⟩ := Good.mem_good.1 hZ
    obtain ⟨c1, c2, c3⟩ := h.vis_class hYQ hZQ hp2 a1 a2 b1 b2
    obtain ⟨y, hy⟩ := h.nonempty hYQ
    obtain ⟨w, hw⟩ := h.nonempty hZQ
    obtain ⟨-, d1, d2⟩ := hpart l Y (mem_filter.2 ⟨hYQ, a1, a2⟩) y hy
    obtain ⟨-, e1, e2⟩ := hpart m Z (mem_filter.2 ⟨hZQ, b1, b2⟩) w hw
    obtain ⟨q, hq, hid⟩ := hp2
    exact ⟨l, m, c3, c1, c2, y, w, d1, e1, d2, e2, q, hq, hid z (mem_singleton_self z) y hy w hw⟩
  have hacute : τ.c ^ 2 < τ.a ^ 2 + τ.b ^ 2 := by
    obtain ⟨z, hz, hzo⟩ := exists_mem_ne (show 1 < #S by omega) o
    obtain ⟨l, m, hlm, h1, h2, y, w, h3, h4, h5, h6, hq⟩ := hpair z hz
    refine τ.acute_of_ne (o := o) ?_ (frame_inner hP hlm h5 h6) ?_ hzo h3 h4 hq
    · rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 h1 _ h5
    · exact (Submodule.mem_orthogonal _ _).1 h2 _ h6
  have hne : ∀ x ∈ S, x ≠ o := by
    rintro x hx rfl
    obtain ⟨l, m, hlm, -, -, y, w, -, -, h5, h6, hq⟩ := hpair x hx
    exact τ.not_acute_of_right (frame_inner hP hlm h5 h6) hq hacute
  have hloc : ∀ x ∈ S, ∃ i, x - o ∈ P i ∧ ∀ l, x - o ∈ (P l)ᗮ ↔ l ≠ i := fun x hx =>
    ((mem_plane_of_card hr hE hP (hperp x hx)).resolve_left
      (sub_ne_zero.2 (hne x hx))).2
  have hδ0 : 0 ≤ r * δ₁ := by positivity
  have hcls : ∀ i, (∑ Y ∈ Good.gcls Q (P i) o, wt S Y) * #S ≤ #(inP S o (P i)) := by
    intro i
    have h1 : ((Good.gcls Q (P i) o).biUnion id) ⊆ inP S o (P i) := by
      intro y hy
      obtain ⟨Y, hY, hy⟩ := mem_biUnion.1 hy
      obtain ⟨a, _, b⟩ := hpart i Y hY y hy
      exact mem_filter.2 ⟨a, b⟩
    have h2 := card_union_parts (Q := Good.gcls Q (P i) o) (h.disj.subset (by
      exact_mod_cast Good.gcls_sub _ _))
    have h3 : (#((Good.gcls Q (P i) o).biUnion id) : ℝ) ≤ #(inP S o (P i)) := by
      exact_mod_cast card_le_card h1
    unfold wt
    rw [← sum_div, div_mul_cancel₀ _ hn.ne', ← h2]; exact h3
  have hsize : ∀ i, (1 / (r : ℝ) - δ₁) * #S ≤ #(inP S o (P i)) := fun i =>
    (mul_le_mul_of_nonneg_right (hc i) hn.le).trans (hcls i)
  have hsum : ∑ i, (#(inP S o (P i)) : ℝ) ≤ #S := by
    have h1 : #(univ.biUnion fun i => inP S o (P i)) = ∑ i, #(inP S o (P i)) := by
      refine card_biUnion fun i _ j _ hij => ?_
      change Disjoint (inP S o (P i)) (inP S o (P j))
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a, b⟩ := mem_filter.1 hx
      exact hne x a (sub_eq_zero.1 (frame_disj hP hij b (mem_filter.1 hx').2))
    have h2 : #(univ.biUnion fun i => inP S o (P i)) ≤ #S :=
      card_le_card (biUnion_subset.2 fun i _ => filter_subset _ _)
    rw [h1] at h2; exact_mod_cast h2
  have hup : ∀ i, (#(inP S o (P i)) : ℝ) ≤ (1 / r + r * δ₁) * #S := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i)] at hsum
    have h3 : ∑ _l ∈ univ.erase i, (1 / (r : ℝ) - δ₁) * #S ≤
        ∑ l ∈ univ.erase i, (#(inP S o (P l)) : ℝ) := sum_le_sum fun l _ => hsize l
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one] at h3
    have h4 : ((r : ℝ) - 1) * ((1 / r - δ₁) * #S) = (1 - 1 / r - (r - 1) * δ₁) * #S := by
      field_simp
    rw [h4] at h3
    have : 0 ≤ δ₁ * (#S : ℝ) := by positivity
    linarith
  have hδ6 : δ₁ ≤ 6 * r ^ 2 * δ₁ := by nlinarith
  refine ⟨hP, hne, fun x hx => ⟨_, (hloc x hx).choose_spec.1⟩, fun i => le_trans ?_ (hsize i),
    fun i x hx => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hn.le
  obtain ⟨hxS, hxi⟩ := mem_filter.1 hx
  have hxl : ∀ l, x - o ∈ (P l)ᗮ → l ≠ i := by
    rintro l hl rfl
    exact hne x hxS (sub_eq_zero.1 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hl _ hxi)))
  -- all transversal pairs
  have hall : (#{t ∈ S ×ˢ S | Trans P o i t.1 t.2} : ℝ) ≤
      (((r : ℝ) - 1) * (r - 2)) * (1 / r + r * δ₁) ^ 2 * (#S : ℝ) ^ 2 := by
    have h1 : {t ∈ S ×ˢ S | Trans P o i t.1 t.2} ⊆
        (univ.erase i).offDiag.biUnion fun u => inP S o (P u.1) ×ˢ inP S o (P u.2) := by
      rintro ⟨y, z⟩ ht
      obtain ⟨h1, j, k, h2, h3, h4, h5, h6⟩ := mem_filter.1 ht
      obtain ⟨hy, hz⟩ := mem_product.1 h1
      exact mem_biUnion.2 ⟨(j, k), mem_offDiag.2 ⟨mem_erase.2 ⟨h2, mem_univ _⟩,
        mem_erase.2 ⟨h3, mem_univ _⟩, h4⟩,
        mk_mem_product (mem_filter.2 ⟨hy, h5⟩) (mem_filter.2 ⟨hz, h6⟩)⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    have h3 : (#{t ∈ S ×ˢ S | Trans P o i t.1 t.2} : ℝ) ≤
        ∑ u ∈ (univ.erase i).offDiag, (#(inP S o (P u.1)) : ℝ) * #(inP S o (P u.2)) := by
      simp only [card_product] at h2; exact_mod_cast h2
    refine h3.trans ((sum_le_sum fun u _ => mul_le_mul (hup _) (hup _) (Nat.cast_nonneg _)
      (by positivity)).trans (le_of_eq ?_))
    rw [sum_const, offDiag_card, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : (((r - 1) * (r - 1) - (r - 1) : ℕ) : ℝ) = ((r : ℝ) - 1) * (r - 2) := by
      have : (r - 1) * (r - 1) - (r - 1) = (r - 1) * (r - 2) := by
        obtain ⟨c, hc⟩ : ∃ c, r = c + 2 := ⟨r - 2, by omega⟩
        rw [show r - 1 = c + 1 by omega, show r - 2 = c by omega, Nat.mul_succ,
          Nat.add_sub_cancel]
      rw [this, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [this]; ring
  have hgood : (dens r - κ - 2 * r * δ₁) * (#S : ℝ) ^ 2 ≤
      #{t ∈ S ×ˢ S | Trans P o i t.1 t.2 ∧ τ.Q x t.1 t.2} := by
    have h1 := h.vis_good hr hP hc hδ hxS
    have h2 := sum_card_le_pairs (S := S) h.sub h.disj
      (F := {p ∈ Good.good Q P o ×ˢ Good.good Q P o | τ.TId {x} p.1 p.2}) (by
        refine (filter_subset _ _).trans (product_subset_product ?_ ?_) <;>
          exact biUnion_subset.2 fun l _ => Good.gcls_sub _ _)
      (P := fun y z => Trans P o i y z ∧ τ.Q x y z) (by
        rintro ⟨Y, Z⟩ hp y hy z hz
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨hY, hZ⟩ := mem_product.1 hp1
        obtain ⟨hYQ, l, a1, a2⟩ := Good.mem_good.1 hY
        obtain ⟨hZQ, m, b1, b2⟩ := Good.mem_good.1 hZ
        obtain ⟨c1, c2, c3⟩ := h.vis_class hYQ hZQ hp2 a1 a2 b1 b2
        obtain ⟨-, -, d2⟩ := hpart l Y (mem_filter.2 ⟨hYQ, a1, a2⟩) y hy
        obtain ⟨-, -, e2⟩ := hpart m Z (mem_filter.2 ⟨hZQ, b1, b2⟩) z hz
        obtain ⟨q, hq, hid⟩ := hp2
        exact ⟨⟨l, m, hxl l c1, hxl m c2, c3, d2, e2⟩, q, hq,
          hid x (mem_singleton_self x) y hy z hz⟩)
    refine le_trans ?_ (h2.trans (le_of_eq (by congr)))
    have h3 : ∑ p ∈ Good.good Q P o ×ˢ Good.good Q P o with τ.TId {x} p.1 p.2,
        wt S p.1 * wt S p.2 = (∑ p ∈ Good.good Q P o ×ˢ Good.good Q P o with τ.TId {x} p.1 p.2,
          ((#p.1 : ℝ) * #p.2)) / (#S : ℝ) ^ 2 := by
      rw [sum_div]
      exact sum_congr rfl fun p _ => by unfold wt; rw [div_mul_div_comm, ← sq]
    rw [h3, le_div_iff₀ (by positivity)] at h1
    exact h1
  have hsplit : (#{t ∈ S ×ˢ S | Trans P o i t.1 t.2 ∧ τ.Q x t.1 t.2} : ℝ) +
      #{t ∈ S ×ˢ S | Trans P o i t.1 t.2 ∧ ¬ τ.Q x t.1 t.2} =
      #{t ∈ S ×ˢ S | Trans P o i t.1 t.2} := by
    rw [← filter_filter, ← filter_filter]
    exact_mod_cast card_filter_add_card_filter_not _
  have h9 := mul_le_mul_of_nonneg_right n2 (sq_nonneg (#S : ℝ))
  have h10 : (κ + 2 * r * δ₁ + 3 * r ^ 2 * δ₁) * (#S : ℝ) ^ 2 ≤ 6 * r ^ 2 * δ₁ * (#S : ℝ) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 1 * δ₁ + 2 * r * δ₁ + 3 * r ^ 2 * δ₁ ≤ 6 * r ^ 2 * δ₁ := by
      rw [← add_mul, ← add_mul]; exact mul_le_mul_of_nonneg_right (by nlinarith) hδ
    linarith
  linarith

/-- Large maximizing sets with at least the Lenz count, up to a small error, are planar. -/
theorem planar_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S →
      (dens r - η) * (#S : ℝ) ^ 3 ≤ ordCnt (τ.Q (E := E)) S →
        ∃ (P : Fin r → Submodule ℝ E) (o : E), Planar τ S P o δ := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) ^ 5 := by positivity
  set κ := min δ 1 / (10 ^ 4 * (r : ℝ) ^ 5) with hκ
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  have hκ0 : 0 < κ := by positivity
  have hκ5 : (r : ℝ) ^ 5 * κ = min δ 1 / 10 ^ 4 := by rw [hκ]; field_simp
  have hk1 : (r : ℝ) ^ 5 * κ ≤ 1 / 10 ^ 4 := by
    rw [hκ5]; have := min_le_right δ 1; linarith
  have hk2 : (r : ℝ) ^ 5 * κ ≤ δ / 10 ^ 4 := by
    rw [hκ5]; have := min_le_left δ 1; linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have h35 : (r : ℝ) ^ 3 * κ ≤ (r : ℝ) ^ 5 * κ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 (by norm_num)) hκ0.le
  have h15 : κ ≤ (r : ℝ) ^ 5 * κ := le_mul_of_one_le_left hκ0.le (one_le_pow₀ hr1)
  have hδ1 : κ ≤ 62 * r * κ := by nlinarith
  have hnum := dens_num hr (δ₁ := 62 * r * κ) (κ := κ) (by positivity) hδ1 (by
    calc (r : ℝ) ^ 4 * (62 * r * κ) = 62 * ((r : ℝ) ^ 5 * κ) := by ring
      _ ≤ 1 / 100 := by linarith)
  have hκD : κ ≤ dens r := by
    have : 0 ≤ 2 * (r : ℝ) * (62 * r * κ) := by positivity
    linarith [hnum.2.2]
  obtain ⟨N, hN⟩ := good_exists E hκ0 hκD
  refine ⟨κ / 4, by positivity, max N 2, fun τ S hS hext hlow => ?_⟩
  obtain ⟨Q, hQ⟩ := hN τ S (le_of_max_le_left hS) hext hlow
  obtain ⟨P, o, hP, hc⟩ := hQ.exists_center hr hE hκ0 (by linarith)
  refine ⟨P, o, ?_⟩
  have h := hQ.planar hr hE hP hc (by positivity) hδ1 (by
    calc (r : ℝ) ^ 4 * (62 * r * κ) = 62 * ((r : ℝ) ^ 5 * κ) := by ring
      _ ≤ 1 / 100 := by linarith) (le_of_max_le_right hS)
  have hle : 6 * (r : ℝ) ^ 2 * (62 * r * κ) ≤ δ := by
    calc _ = 372 * ((r : ℝ) ^ 3 * κ) := by ring
      _ ≤ δ := by linarith
  exact ⟨h.frame, h.ne, h.mem, fun i => le_trans (mul_le_mul_of_nonneg_right
    (by linarith) (Nat.cast_nonneg _)) (h.size i), fun i x hx => (h.bad i x hx).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))⟩

end ErdosPurdyTriangleShapes
