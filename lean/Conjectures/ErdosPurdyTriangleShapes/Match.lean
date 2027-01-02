import Conjectures.ErdosPurdyTriangleShapes.Defs

/-!
# One matching of the sides on regular parts

With two points fixed, a matching of the sides is a system of equations affine in the lift of the
third point.  On regular parts it holds identically or on a small fraction of the triples, and an
identity makes all three cross-distances constant.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A system of equations affine in the lift `(z, ‖z‖²)`. -/
def Aff (M : E → Prop) : Prop := ∃ F : Set (ℝ × E × ℝ), ∀ z, M z ↔ ∀ f ∈ F, ev f z = 0

lemma dich {ε : ℝ} {Z : Finset E} (hZ : Reg ev ε Z) {M : E → Prop} (hM : Aff M) :
    (∀ z ∈ Z, M z) ∨ (#{z ∈ Z | M z} : ℝ) ≤ ε * #Z := by
  obtain ⟨F, hF⟩ := hM
  by_cases h : ∀ z ∈ Z, M z
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨z, hz, hn⟩ := h
    rw [hF] at hn
    push Not at hn
    obtain ⟨f, hf, hfz⟩ := hn
    refine le_trans ?_ ((hZ f).resolve_left fun h => hfz (h z hz))
    exact_mod_cast card_le_card fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h1, (hF y).1 h2 f hf⟩

lemma exists_ev_sphere (x : E) (k : ℝ) : ∃ f : ℝ × E × ℝ, ∀ z, ev f z = 0 ↔ ‖x - z‖ ^ 2 = k := by
  refine ⟨(‖x‖ ^ 2 - k, (-2 : ℝ) • x, 1), fun y => ?_⟩
  rw [ev_apply, @norm_sub_sq_real _ _ _ x y]
  simp only [inner_smul_left]
  constructor <;> intro h <;> simp at h ⊢ <;> linarith

lemma dist_eq_iff_sq' {x y : E} {k : ℝ} (hk : 0 ≤ k) : dist x y = k ↔ ‖x - y‖ ^ 2 = k ^ 2 := by
  rw [dist_eq_norm]; exact (pow_left_inj₀ (norm_nonneg _) hk two_ne_zero).symm

lemma aff_dist (x x' : E) {k k' : ℝ} (hk : 0 ≤ k) (hk' : 0 ≤ k') :
    Aff fun z => dist x z = k ∧ dist x' z = k' := by
  obtain ⟨f, hf⟩ := exists_ev_sphere x (k ^ 2)
  obtain ⟨g, hg⟩ := exists_ev_sphere x' (k' ^ 2)
  refine ⟨{f, g}, fun z => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, hf, hg,
    dist_eq_iff_sq' hk, dist_eq_iff_sq' hk']

lemma aff_const (Y : Finset E) : Aff fun z => ∀ y ∈ Y, ∀ y' ∈ Y, dist z y = dist z y' := by
  refine ⟨{f | ∃ y ∈ Y, ∃ y' ∈ Y, ∀ z, ev f z = 0 ↔ dist z y = dist z y'}, fun z => ?_⟩
  constructor
  · rintro h f ⟨y, hy, y', hy', hf⟩; exact (hf z).2 (h y hy y' hy')
  · intro h y hy y' hy'
    obtain ⟨f, hf⟩ := exists_ev_apex y y'
    exact (hf z).1 (h f ⟨y, hy, y', hy', hf⟩)

/-! ### Affinity of a matching in each variable -/

variable {L : Set ℝ} {q : ℝ × ℝ × ℝ}

lemma Mat.rot {a b c : ℝ} {x y z : E} : Mat L (a, b, c) x y z ↔ Mat L (b, c, a) y z x :=
  ⟨fun ⟨t, ht, h1, h2, h3⟩ => ⟨t, ht, h2, h3, h1⟩, fun ⟨t, ht, h1, h2, h3⟩ => ⟨t, ht, h3, h1, h2⟩⟩

lemma aff_mat (hL : ∀ t ∈ L, 0 < t) (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) (x y : E) :
    Aff fun z => Mat L q x y z := by
  by_cases h : ∃ t ∈ L, dist x y = t * q.1
  · obtain ⟨t, ht, hd⟩ := h
    have h0 := hL t ht
    obtain ⟨F, hF⟩ := aff_dist y x (k := t * q.2.1) (k' := t * q.2.2)
      (mul_pos h0 hq.2.1).le (mul_pos h0 hq.2.2).le
    refine ⟨F, fun z => (Iff.trans ?_ (hF z))⟩
    constructor
    · rintro ⟨t', ht', h1, h2, h3⟩
      have : t' = t := mul_right_cancel₀ hq.1.ne' (h1.symm.trans hd)
      subst this
      exact ⟨h2, by rw [dist_comm]; exact h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨t, ht, hd, h2, by rw [dist_comm]; exact h3⟩
  · refine ⟨{(1, 0, 0)}, fun z => ?_⟩
    simp only [Set.mem_singleton_iff, forall_eq, ev_apply]
    constructor
    · rintro ⟨t, ht, h1, -⟩; exact absurd ⟨t, ht, h1⟩ h
    · intro h; simp at h

lemma aff_mat₂ (hL : ∀ t ∈ L, 0 < t) (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) (x z : E) :
    Aff fun y => Mat L q x y z := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨F, hF⟩ := aff_mat (q := (c, a, b)) hL ⟨hq.2.2, hq.1, hq.2.1⟩ z x
  exact ⟨F, fun y => (Mat.rot.trans Mat.rot).trans (hF y)⟩

lemma aff_mat₁ (hL : ∀ t ∈ L, 0 < t) (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) (y z : E) :
    Aff fun x => Mat L q x y z := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨F, hF⟩ := aff_mat (q := (b, c, a)) hL ⟨hq.2.1, hq.2.2, hq.1⟩ y z
  exact ⟨F, fun x => Mat.rot.trans (hF x)⟩

/-! ### Counting -/

lemma card_rows {α β : Type*} (X : Finset α) (Y : Finset β) (M : α → β → Prop) {κ ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ x ∈ X, (∀ y ∈ Y, M x y) ∨ (#{y ∈ Y | M x y} : ℝ) ≤ ε * #Y)
    (hG : (#{x ∈ X | ∀ y ∈ Y, M x y} : ℝ) ≤ κ * #X) :
    (#{t ∈ X ×ˢ Y | M t.1 t.2} : ℝ) ≤ (κ + ε) * (#X * #Y) := by
  rw [card_filter_prod_eq_sum]
  push_cast
  calc ∑ x ∈ X, (#{y ∈ Y | M x y} : ℝ)
      ≤ ∑ x ∈ X, (ε * #Y + if (∀ y ∈ Y, M x y) then (#Y : ℝ) else 0) := by
        refine sum_le_sum fun x hx => ?_
        have h1 : (#{y ∈ Y | M x y} : ℝ) ≤ #Y := by exact_mod_cast card_filter_le _ _
        have h2 : 0 ≤ ε * (#Y : ℝ) := by positivity
        split_ifs with h3
        · linarith
        · have := (h x hx).resolve_left h3; linarith
    _ = ε * #Y * #X + #{x ∈ X | ∀ y ∈ Y, M x y} * #Y := by
        rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg (α := ℝ) #Y)
        linarith

lemma card_mat₂ {ε : ℝ} (h0 : 0 ≤ ε) (hL : ∀ t ∈ L, 0 < t) (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2)
    (x : E) {Y Z : Finset E} (hY : Reg ev ε Y) (hZ : Reg ev ε Z)
    (h : ¬ ∀ y ∈ Y, ∀ z ∈ Z, Mat L q x y z) :
    (#{t ∈ Y ×ˢ Z | Mat L q x t.1 t.2} : ℝ) ≤ 2 * ε * (#Y * #Z) := by
  push Not at h
  obtain ⟨y0, hy0, z0, hz0, h⟩ := h
  rw [two_mul]
  refine card_rows Y Z _ h0 (fun y _ => dich hZ (aff_mat hL hq x y)) ?_
  refine le_trans ?_ ((dich hY (aff_mat₂ hL hq x z0)).resolve_left fun h1 => h (h1 y0 hy0))
  exact_mod_cast card_le_card fun y hy => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, h2 z0 hz0⟩

lemma card_mat₃ {ε : ℝ} (h0 : 0 ≤ ε) (hL : ∀ t ∈ L, 0 < t) (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2)
    {X Y Z : Finset E} (hX : Reg ev ε X) (hY : Reg ev ε Y) (hZ : Reg ev ε Z)
    (h : ¬ ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Mat L q x y z) :
    (#{t ∈ X ×ˢ (Y ×ˢ Z) | Mat L q t.1 t.2.1 t.2.2} : ℝ) ≤ 3 * ε * (#X * (#Y * #Z)) := by
  push Not at h
  obtain ⟨x0, hx0, y0, hy0, z0, hz0, h⟩ := h
  have h3 : 3 * ε = ε + 2 * ε := by ring
  rw [h3]
  have := card_rows X (Y ×ˢ Z) (fun x p => Mat L q x p.1 p.2) (κ := ε) (ε := 2 * ε)
    (by positivity) (fun x _ => ?_) ?_
  · rw [card_product] at this; push_cast at this; exact this
  · by_cases h1 : ∀ y ∈ Y, ∀ z ∈ Z, Mat L q x y z
    · exact Or.inl fun p hp => h1 _ (mem_product.1 hp).1 _ (mem_product.1 hp).2
    · right; rw [card_product]; push_cast; exact card_mat₂ h0 hL hq x hY hZ h1
  · refine le_trans ?_ ((dich hX (aff_mat₁ hL hq y0 z0)).resolve_left fun h1 => h (h1 x0 hx0))
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨h1, h2 (y0, z0) (mk_mem_product hy0 hz0)⟩

/-- All points of `Y` are at one distance from all points of `X`. -/
def CD (X Y : Finset E) : Prop := ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, dist x y = dist x' y'

lemma CD.symm {X Y : Finset E} (h : CD X Y) : CD Y X := fun x hx x' hx' y hy y' hy' => by
  rw [dist_comm x, dist_comm x']; exact h y hy y' hy' x hx x' hx'

lemma cd_of_mat (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) {X Y Z : Finset E} (hZ : Z.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Mat L q x y z) : CD X Y := by
  obtain ⟨z, hz⟩ := hZ
  have h1 : ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, dist x y = dist x' y := by
    intro x hx x' hx' y hy
    obtain ⟨t, _, h1, h2, -⟩ := h x hx y hy z hz
    obtain ⟨t', _, h1', h2', -⟩ := h x' hx' y hy z hz
    have : t = t' := mul_right_cancel₀ hq.2.1.ne' (h2.symm.trans h2')
    rw [h1, h1', this]
  have h2 : ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, dist x y = dist x y' := by
    intro x hx y hy y' hy'
    obtain ⟨t, _, h1, -, h2⟩ := h x hx y hy z hz
    obtain ⟨t', _, h1', -, h2'⟩ := h x hx y' hy' z hz
    have : t = t' := mul_right_cancel₀ hq.2.2.ne' (h2.symm.trans h2')
    rw [h1, h1', this]
  intro x hx x' hx' y hy y' hy'
  rw [h1 x hx x' hx' y hy, h2 x' hx' y hy y' hy']

lemma cd_all (hq : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2) {X Y Z : Finset E} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Mat L q x y z) : CD X Y ∧ CD X Z ∧ CD Y Z := by
  obtain ⟨a, b, c⟩ := q
  refine ⟨cd_of_mat hq hZ h, (cd_of_mat (L := L) (q := (c, a, b)) ⟨hq.2.2, hq.1, hq.2.1⟩ hY
    fun z hz x hx y hy => ?_).symm, cd_of_mat (L := L) (q := (b, c, a)) ⟨hq.2.1, hq.2.2, hq.1⟩ hX
    fun y hy z hz x hx => Mat.rot.1 (h x hx y hy z hz)⟩
  exact Mat.rot.1 (Mat.rot.1 (h x hx y hy z hz))

lemma CD.ortho {X Y : Finset E} (h : CD X Y) : dir X ⟂ dir Y :=
  dir_isOrtho_of fun _ hx _ hx' _ hy _ hy' =>
    inner_diff_eq_zero (h _ hx _ hx _ hy _ hy') (h _ hx' _ hx' _ hy _ hy')

namespace Target

variable (τ : Target)

/-- Some matching of the sides holds on the whole product. -/
def TId (X Y Z : Finset E) : Prop :=
  ∃ q ∈ τ.sides, ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, Mat τ.L q x y z

lemma TId.cd {τ : Target} {X Y Z : Finset E} (h : τ.TId X Y Z) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hZ : Z.Nonempty) : CD X Y ∧ CD X Z ∧ CD Y Z := by
  obtain ⟨q, hq, h⟩ := h
  exact cd_all (τ.sides_pos hq) hX hY hZ h

lemma card_exists_le {α : Type*} (s : Finset α) (M : ℝ × ℝ × ℝ → α → Prop) {k : ℝ} (hk : 0 ≤ k)
    {P : α → Prop} (hP : ∀ t, P t → ∃ q ∈ τ.sides, M q t)
    (h : ∀ q ∈ τ.sides, (#{t ∈ s | M q t} : ℝ) ≤ k) :
    (#{t ∈ s | P t} : ℝ) ≤ 6 * k := by
  have h1 : #{t ∈ s | P t} ≤ ∑ q ∈ τ.sides, #{t ∈ s | M q t} := by
    refine le_trans (card_le_card fun t ht => ?_) card_biUnion_le
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨q, hq, h2⟩ := hP t h2
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨h1, h2⟩⟩
  calc _ ≤ ((∑ q ∈ τ.sides, #{t ∈ s | M q t} : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _q ∈ τ.sides, k := by push_cast; exact sum_le_sum h
    _ = #τ.sides * k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 6 * k := mul_le_mul_of_nonneg_right (by exact_mod_cast τ.card_sides) hk

lemma card_Q₂ {ε : ℝ} (h0 : 0 ≤ ε) (x : E) {Y Z : Finset E} (hY : Reg ev ε Y) (hZ : Reg ev ε Z)
    (h : ¬ τ.TId {x} Y Z) :
    (#{t ∈ Y ×ˢ Z | τ.Q x t.1 t.2} : ℝ) ≤ 12 * ε * (#Y * #Z) := by
  have := τ.card_exists_le (Y ×ˢ Z) (fun q t => Mat τ.L q x t.1 t.2)
    (k := 2 * ε * (#Y * #Z)) (by positivity) (P := fun t => τ.Q x t.1 t.2) (fun _ h => h) fun q hq =>
      card_mat₂ h0 τ.hL (τ.sides_pos hq) x hY hZ fun h1 => h ⟨q, hq, by simpa using h1⟩
  calc _ ≤ 6 * (2 * ε * (#Y * #Z : ℝ)) := this
    _ = _ := by ring

lemma card_Q₃ {ε : ℝ} (h0 : 0 ≤ ε) {X Y Z : Finset E} (hX : Reg ev ε X) (hY : Reg ev ε Y)
    (hZ : Reg ev ε Z) (h : ¬ τ.TId X Y Z) :
    (#{t ∈ X ×ˢ (Y ×ˢ Z) | τ.Q t.1 t.2.1 t.2.2} : ℝ) ≤ 18 * ε * (#X * (#Y * #Z)) := by
  have := τ.card_exists_le (X ×ˢ (Y ×ˢ Z)) (fun q t => Mat τ.L q t.1 t.2.1 t.2.2)
    (k := 3 * ε * (#X * (#Y * #Z))) (by positivity) (P := fun t => τ.Q t.1 t.2.1 t.2.2) (fun _ h => h) fun q hq =>
      card_mat₃ h0 τ.hL (τ.sides_pos hq) hX hY hZ fun h1 => h ⟨q, hq, h1⟩
  calc _ ≤ 6 * (3 * ε * (#X * (#Y * #Z) : ℝ)) := this
    _ = _ := by ring

end Target

end ErdosPurdyTriangleShapes
