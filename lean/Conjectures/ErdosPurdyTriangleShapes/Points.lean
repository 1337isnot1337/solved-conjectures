import Conjectures.ErdosPurdyTriangleShapes.Center

/-!
# Every point of a maximizing set lies in one of the planes

The output is `Planar`: the points split among `r` mutually orthogonal planes through a common
center, and every point completes almost all pairs from two other planes.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points of `S` in the plane `o + P`. -/
noncomputable def inP (S : Finset E) (o : E) (P : Submodule ℝ E) : Finset E := {x ∈ S | x - o ∈ P}

/-- `y` and `z` lie in two distinct planes other than the `i`-th. -/
def Trans {r : ℕ} (P : Fin r → Submodule ℝ E) (o : E) (i : Fin r) (y z : E) : Prop :=
  ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ y - o ∈ P j ∧ z - o ∈ P k

/-- The points lie in mutually orthogonal planes and almost all transversal triples qualify. -/
structure Planar (τ : Target) (S : Finset E) {r : ℕ} (P : Fin r → Submodule ℝ E) (o : E)
    (δ : ℝ) : Prop where
  frame : IsFrame P
  ne : ∀ x ∈ S, x ≠ o
  mem : ∀ x ∈ S, ∃ i, x - o ∈ P i
  size : ∀ i, (1 / (r : ℝ) - δ) * #S ≤ #(inP S o (P i))
  bad : ∀ i, ∀ x ∈ inP S o (P i),
    (#{t ∈ S ×ˢ S | Trans P o i t.1 t.2 ∧ ¬ τ.Q x t.1 t.2} : ℝ) ≤ δ * (#S : ℝ) ^ 2

/-! ### Triangles with vertices on orthogonal lines through `o` -/

lemma dist_sq_ortho {o x y : E} (h : ⟪x - o, y - o⟫ = 0) :
    dist x y ^ 2 = ‖x - o‖ ^ 2 + ‖y - o‖ ^ 2 := by
  have : x - y = (x - o) - (y - o) := by abel
  rw [dist_eq_norm, this, norm_sub_sq_real, h]; ring

namespace Target

variable (τ : Target)

lemma Q_sq {o x y z : E} (h1 : ⟪x - o, y - o⟫ = 0) (h2 : ⟪y - o, z - o⟫ = 0)
    (h3 : ⟪z - o, x - o⟫ = 0) (hq : τ.Q x y z) : ∃ t ∈ τ.L, ∃ q ∈ τ.sides,
      ‖x - o‖ ^ 2 + ‖y - o‖ ^ 2 = t ^ 2 * q.1 ^ 2 ∧ ‖y - o‖ ^ 2 + ‖z - o‖ ^ 2 = t ^ 2 * q.2.1 ^ 2 ∧
      ‖z - o‖ ^ 2 + ‖x - o‖ ^ 2 = t ^ 2 * q.2.2 ^ 2 := by
  obtain ⟨q, hq, t, ht, e1, e2, e3⟩ := hq
  refine ⟨t, ht, q, hq, ?_, ?_, ?_⟩
  · rw [← dist_sq_ortho h1, e1, mul_pow]
  · rw [← dist_sq_ortho h2, e2, mul_pow]
  · rw [← dist_sq_ortho h3, e3, mul_pow]

lemma sq_le : τ.a ^ 2 ≤ τ.b ^ 2 ∧ τ.b ^ 2 ≤ τ.c ^ 2 ∧ 0 < τ.a ^ 2 := by
  have h1 := τ.pos
  have h2 := τ.hab
  have h3 := τ.hbc
  exact ⟨pow_le_pow_left₀ h1.le h2 2, pow_le_pow_left₀ (h1.le.trans h2) h3 2, by positivity⟩

lemma acute_of_ne {o x y z : E} (h1 : ⟪x - o, y - o⟫ = 0) (h2 : ⟪y - o, z - o⟫ = 0)
    (h3 : ⟪z - o, x - o⟫ = 0) (hx : x ≠ o) (hy : y ≠ o) (hz : z ≠ o) (hq : τ.Q x y z) :
    τ.c ^ 2 < τ.a ^ 2 + τ.b ^ 2 := by
  obtain ⟨t, ht, q, hq, e1, e2, e3⟩ := τ.Q_sq h1 h2 h3 hq
  have ht' : 0 < t ^ 2 := by have := τ.hL t ht; positivity
  have ux : 0 < ‖x - o‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  have uy : 0 < ‖y - o‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hy); positivity
  have uz : 0 < ‖z - o‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hz); positivity
  refine lt_of_mul_lt_mul_left ?_ ht'.le
  rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at e1 e2 e3 <;>
    linarith

lemma not_acute_of_right {o y z : E} (h2 : ⟪y - o, z - o⟫ = 0) (hq : τ.Q o y z) :
    ¬ τ.c ^ 2 < τ.a ^ 2 + τ.b ^ 2 := by
  obtain ⟨t, ht, q, hq, e1, e2, e3⟩ := τ.Q_sq (o := o) (x := o) (by simp) h2 (by simp) hq
  have ht' : 0 < t ^ 2 := by have := τ.hL t ht; positivity
  obtain ⟨s1, s2, s3⟩ := τ.sq_le
  have s1' := mul_le_mul_of_nonneg_left s1 ht'.le
  have s2' := mul_le_mul_of_nonneg_left s2 ht'.le
  have s3' := mul_pos ht' s3
  simp only [sub_self, norm_zero] at e1 e2 e3
  intro h
  have h' := mul_lt_mul_of_pos_left h ht'
  rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at e1 e2 e3 <;>
    linarith

end Target

variable [FiniteDimensional ℝ E] {τ : Target} {S : Finset E} {Q : Finset (Finset E)} {κ : ℝ}

lemma frame_inner {r : ℕ} {P : Fin r → Submodule ℝ E} (hP : IsFrame P) {i j : Fin r}
    (hij : i ≠ j) {u v : E} (hu : u ∈ P i) (hv : v ∈ P j) : ⟪u, v⟫ = 0 :=
  Submodule.isOrtho_iff_inner_eq.1 (hP.ortho i j hij) u hu v hv

lemma frame_disj {r : ℕ} {P : Fin r → Submodule ℝ E} (hP : IsFrame P) {i j : Fin r}
    (hij : i ≠ j) {u : E} (hu : u ∈ P i) (hv : u ∈ P j) : u = 0 :=
  inner_self_eq_zero.1 (frame_inner hP hij hu hv)

/-- Numerical requirements. -/
lemma dens_num {r : ℕ} (hr : 3 ≤ r) {δ₁ κ : ℝ} (hδ : 0 ≤ δ₁) (hκδ : κ ≤ δ₁)
    (h4 : (r : ℝ) ^ 4 * δ₁ ≤ 1 / 100) :
    (((r : ℝ) - 2) * (r - 3)) * (1 / r + r * δ₁) ^ 2 + 2 * r * δ₁ < dens r - κ ∧
    (((r : ℝ) - 1) * (r - 2)) * (1 / r + r * δ₁) ^ 2 ≤ dens r + 3 * r ^ 2 * δ₁ ∧
    2 * r * δ₁ + κ < dens r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : 0 < (r : ℝ) ^ 2 := by positivity
  have h1 : (1 / (r : ℝ) + r * δ₁) ^ 2 = 1 / (r : ℝ) ^ 2 + (2 * δ₁ + r ^ 2 * δ₁ ^ 2) := by
    field_simp; ring
  have h2 : (r : ℝ) ^ 2 * δ₁ ≤ 1 := by
    have : (r : ℝ) ^ 2 * 1 ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ 2 := by gcongr; nlinarith
    nlinarith
  have h3 : 2 * δ₁ + (r : ℝ) ^ 2 * δ₁ ^ 2 ≤ 3 * δ₁ := by nlinarith
  have h5 : 0 ≤ 2 * δ₁ + (r : ℝ) ^ 2 * δ₁ ^ 2 := by positivity
  have hd : dens r = ((r : ℝ) - 1) * (r - 2) * (1 / (r : ℝ) ^ 2) := by unfold dens; ring
  have h6 : (r : ℝ) ^ 2 * δ₁ ≤ 1 / 100 * (1 / (r : ℝ) ^ 2) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hr2]; linarith
  have hi : 0 < 1 / (r : ℝ) ^ 2 := by positivity
  have h7 : (r : ℝ) * δ₁ ≤ (r : ℝ) ^ 2 * δ₁ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hδ
  have h8 : δ₁ ≤ (r : ℝ) ^ 2 * δ₁ := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hd]
    have h9 : ((r : ℝ) - 2) * (r - 3) * (2 * δ₁ + r ^ 2 * δ₁ ^ 2) ≤ r ^ 2 * (3 * δ₁) := by
      gcongr; nlinarith
    nlinarith
  · rw [h1, hd]
    have h9 : ((r : ℝ) - 1) * (r - 2) * (2 * δ₁ + r ^ 2 * δ₁ ^ 2) ≤ r ^ 2 * (3 * δ₁) := by
      gcongr; nlinarith
    linarith
  · rw [hd]
    have : 2 * (1 / (r : ℝ) ^ 2) ≤ ((r : ℝ) - 1) * (r - 2) * (1 / (r : ℝ) ^ 2) := by
      gcongr; nlinarith
    linarith

namespace Good

variable {D : ℝ} {r : ℕ} {P : Fin r → Submodule ℝ E} {o : E}

lemma gcls_sub (P : Submodule ℝ E) (o : E) : gcls Q P o ⊆ Q := filter_subset _ _

lemma gcls_disj (h : Good τ S Q D κ) (hP : IsFrame P) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (gcls Q (P i) o) (gcls Q (P j) o) := by
  rw [Finset.disjoint_left]
  intro Y h1 h2
  obtain ⟨hY, h1, _⟩ := mem_filter.1 h1
  have h3 := hP.ortho i j hij
  rw [← h1, ← (mem_filter.1 h2).2.1, Submodule.isOrtho_self] at h3
  exact h.ne_bot hY h3

/-- The union of the classes. -/
noncomputable def good (Q : Finset (Finset E)) (P : Fin r → Submodule ℝ E) (o : E) :
    Finset (Finset E) := univ.biUnion fun l => gcls Q (P l) o

lemma mem_good {Y : Finset E} : Y ∈ good Q P o ↔ Y ∈ Q ∧ ∃ l, dir Y = P l ∧ Se o Y := by
  simp only [good, mem_biUnion, mem_univ, true_and, gcls, mem_filter]
  exact ⟨fun ⟨l, h1, h2⟩ => ⟨h1, l, h2⟩, fun ⟨h1, l, h2⟩ => ⟨l, h1, h2⟩⟩

section

variable {δ₁ : ℝ} (hr : 3 ≤ r) (h : Good τ S Q D κ) (hP : IsFrame P)
  (hc : ∀ l, 1 / (r : ℝ) - δ₁ ≤ ∑ Y ∈ gcls Q (P l) o, wt S Y) (hδ : 0 ≤ δ₁)

include hr h hP hc hδ

lemma rest_le : ∑ Y ∈ Q \ good Q P o, wt S Y ≤ r * δ₁ := by
  have h1 := sum_sdiff (f := wt S) (show good Q P o ⊆ Q from
    biUnion_subset.2 fun l _ => gcls_sub _ _)
  have h2 : ∑ Y ∈ good Q P o, wt S Y = ∑ l, ∑ Y ∈ gcls Q (P l) o, wt S Y :=
    sum_biUnion fun i _ j _ hij => h.gcls_disj hP hij
  have h3 : ∑ _l : Fin r, (1 / (r : ℝ) - δ₁) ≤ ∑ l, ∑ Y ∈ gcls Q (P l) o, wt S Y :=
    sum_le_sum fun l _ => hc l
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    mul_one_div_cancel (by positivity)] at h3
  have := h.tot_le
  linarith

lemma cls_le (l : Fin r) : ∑ Y ∈ gcls Q (P l) o, wt S Y ≤ 1 / r + r * δ₁ := by
  have h2 : ∑ Y ∈ good Q P o, wt S Y = ∑ l, ∑ Y ∈ gcls Q (P l) o, wt S Y :=
    sum_biUnion fun i _ j _ hij => h.gcls_disj hP hij
  have h1 : ∑ Y ∈ good Q P o, wt S Y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun l _ => gcls_sub _ _)
      fun Y _ _ => wt_nonneg S Y).trans h.tot_le
  rw [h2, ← add_sum_erase _ _ (mem_univ l)] at h1
  have h3 : ∑ _l ∈ univ.erase l, (1 / (r : ℝ) - δ₁) ≤
      ∑ l ∈ univ.erase l, ∑ Y ∈ gcls Q (P l) o, wt S Y := sum_le_sum fun l _ => hc l
  rw [sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at h3
  have h4 : ((r : ℝ) - 1) * (1 / r - δ₁) = 1 - 1 / r - (r - 1) * δ₁ := by
    field_simp
  rw [h4] at h3
  linarith

/-- The visible pairs with both parts in the classes carry almost all the visible weight. -/
lemma vis_good {z : E} (hz : z ∈ S) : D - κ - 2 * r * δ₁ ≤
    ∑ p ∈ good Q P o ×ˢ good Q P o with τ.TId {z} p.1 p.2, wt S p.1 * wt S p.2 := by
  have hw := wt_nonneg S
  have hnn : ∀ p : Finset E × Finset E, 0 ≤ wt S p.1 * wt S p.2 := fun p => mul_nonneg (hw _) (hw _)
  have hR := rest_le hr h hP hc hδ
  set B := Q \ good Q P o
  have hsub : {p ∈ Q ×ˢ Q | τ.TId {z} p.1 p.2} ⊆
      {p ∈ good Q P o ×ˢ good Q P o | τ.TId {z} p.1 p.2} ∪ (B ×ˢ Q ∪ Q ×ˢ B) := by
    rintro ⟨Y, Z⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hY, hZ⟩ := mem_product.1 hp1
    simp only [B, mem_union, mem_filter, mem_product, mem_sdiff, hY, hZ, hp2, true_and, and_true]
    tauto
  have hun : ∀ F G : Finset (Finset E × Finset E), ∑ p ∈ F ∪ G, wt S p.1 * wt S p.2 ≤
      ∑ p ∈ F, wt S p.1 * wt S p.2 + ∑ p ∈ G, wt S p.1 * wt S p.2 := fun F G => by
    have := sum_union_inter (s₁ := F) (s₂ := G) (f := fun p => wt S p.1 * wt S p.2)
    have : 0 ≤ ∑ p ∈ F ∩ G, wt S p.1 * wt S p.2 := sum_nonneg fun p _ => hnn p
    linarith
  have h1 := (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hnn p).trans
      ((hun _ _).trans (add_le_add_right (hun _ _) _))
  have h2 : ∑ p ∈ B ×ˢ Q, wt S p.1 * wt S p.2 ≤ r * δ₁ := by
    rw [sum_product, ← sum_mul_sum]
    exact (mul_le_of_le_one_right (sum_nonneg fun Y _ => hw Y) h.tot_le).trans hR
  have h3 : ∑ p ∈ Q ×ˢ B, wt S p.1 * wt S p.2 ≤ r * δ₁ := by
    rw [sum_product, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun Y _ => hw Y) h.tot_le).trans hR
  have := h.vis z hz
  linarith

omit hr hP hc hδ in
/-- The classes of a visible pair are distinct and perpendicular to `z - o`. -/
lemma vis_class {z : E} {Y Z : Finset E} (hY : Y ∈ Q) (hZ : Z ∈ Q) (ht : τ.TId {z} Y Z)
    {l m : Fin r} (h1 : dir Y = P l) (h1' : Se o Y) (h2 : dir Z = P m) (h2' : Se o Z) :
    z - o ∈ (P l)ᗮ ∧ z - o ∈ (P m)ᗮ ∧ l ≠ m := by
  obtain ⟨c1, c2, c3⟩ := ht.cd (singleton_nonempty z) (h.nonempty hY) (h.nonempty hZ)
  refine ⟨h1 ▸ c1.se.mem_ortho h1', h2 ▸ c2.se.mem_ortho h2', ?_⟩
  rintro rfl
  have h3 := c3.ortho
  rw [h1, ← h2, Submodule.isOrtho_self] at h3
  exact h.ne_bot hZ h3

/-- Every point sees at least `r - 1` classes. -/
lemma card_perp (hD : ((r : ℝ) - 2) * (r - 3) * (1 / r + r * δ₁) ^ 2 + 2 * r * δ₁ < D - κ)
    {z : E} (hz : z ∈ S) : r - 1 ≤ #{l : Fin r | z - o ∈ (P l)ᗮ} := by
  by_contra hlt
  have h0 := vis_good hr h hP hc hδ hz
  set Λ := ({l : Fin r | z - o ∈ (P l)ᗮ} : Finset (Fin r)) with hΛ
  have hw := wt_nonneg S
  have hsub : {p ∈ good Q P o ×ˢ good Q P o | τ.TId {z} p.1 p.2} ⊆
      Λ.offDiag.biUnion fun t => gcls Q (P t.1) o ×ˢ gcls Q (P t.2) o := by
    rintro ⟨Y, Z⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hY, hZ⟩ := mem_product.1 hp1
    obtain ⟨hYQ, l, h1, h1'⟩ := mem_good.1 hY
    obtain ⟨hZQ, m, h2, h2'⟩ := mem_good.1 hZ
    obtain ⟨c1, c2, c3⟩ := h.vis_class hYQ hZQ hp2 h1 h1' h2 h2'
    refine mem_biUnion.2 ⟨(l, m), mem_offDiag.2 ⟨?_, ?_, c3⟩, mk_mem_product ?_ ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, c1⟩
    · exact mem_filter.2 ⟨mem_univ _, c2⟩
    · exact mem_filter.2 ⟨hYQ, h1, h1'⟩
    · exact mem_filter.2 ⟨hZQ, h2, h2'⟩
  have h1 : ∑ p ∈ good Q P o ×ˢ good Q P o with τ.TId {z} p.1 p.2, wt S p.1 * wt S p.2 ≤
      ∑ t ∈ Λ.offDiag, (1 / r + r * δ₁) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hw _) (hw _)).trans ?_
    rw [sum_biUnion]
    · refine sum_le_sum fun t _ => ?_
      rw [sum_product, ← sum_mul_sum, sq]
      exact mul_le_mul (cls_le hr h hP hc hδ _) (cls_le hr h hP hc hδ _)
        (sum_nonneg fun Y _ => hw Y) (by positivity)
    · rintro ⟨l, m⟩ - ⟨l', m'⟩ - hne
      change Disjoint (gcls Q (P l) o ×ˢ gcls Q (P m) o) (gcls Q (P l') o ×ˢ gcls Q (P m') o)
      rw [disjoint_product]
      by_cases hl : l = l'
      · right; exact h.gcls_disj hP fun hm => hne (by rw [hl, hm])
      · left; exact h.gcls_disj hP hl
  rw [sum_const, offDiag_card, nsmul_eq_mul] at h1
  have h2 : ((#Λ * #Λ - #Λ : ℕ) : ℝ) ≤ ((r : ℝ) - 2) * (r - 3) := by
    have h3 : #Λ * #Λ - #Λ ≤ (r - 2) * (r - 3) := by
      obtain ⟨c, hc⟩ : ∃ c, r = c + 3 := ⟨r - 3, by omega⟩
      have h4 : #Λ ≤ c + 1 := by omega
      have : #Λ * #Λ - #Λ = #Λ * (#Λ - 1) := by rw [Nat.mul_sub, mul_one]
      rw [this, show r - 2 = c + 1 by omega, show r - 3 = c by omega]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : (((r - 2) * (r - 3) : ℕ) : ℝ) = ((r : ℝ) - 2) * (r - 3) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hr]; norm_num
    rw [← h4]; exact_mod_cast h3
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (1 / (r : ℝ) + r * δ₁))
  linarith

end

end Good

end ErdosPurdyTriangleShapes
