import Conjectures.ErdosPurdyIsoscelesTriangles.Planes
import Conjectures.ErdosPurdyIsoscelesTriangles.Parts

/-!
# Triangles of one congruence or similarity class: definitions and double counting

`triangleCount S L a b c` counts the unordered noncollinear triples of `S` whose side lengths are
`t a, t b, t c` in some order for some scale `t ∈ L`.  A `Target` bundles the lengths and the set
of allowed scales, and `Target.Q` is the corresponding relation on ordered triples.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Euclidean `d`-space. -/
abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The number of unordered noncollinear triples of points of `S` whose side lengths are
`t * a`, `t * b`, `t * c` for some `t ∈ scales`, in some order.  The scale may depend on the
triple. -/
noncomputable def triangleCount (S : Finset E) (scales : Set ℝ) (a b c : ℝ) : ℕ :=
  #{T ∈ S.powersetCard 3 | ¬ Collinear ℝ ((T : Finset E) : Set E) ∧
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ t ∈ scales, dist x y = t * a ∧ dist y z = t * b ∧ dist z x = t * c}

/-! ### Ordered and unordered triples -/

section Generic

variable {α : Type*} {Q : α → α → α → Prop}

/-- The number of unordered triples carrying the relation `Q`. -/
noncomputable def cnt (Q : α → α → α → Prop) (S : Finset α) : ℕ :=
  #{T ∈ S.powersetCard 3 | ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, Q x y z}

/-- A symmetric relation on triples of distinct points. -/
structure IsSym (Q : α → α → α → Prop) : Prop where
  rot : ∀ {x y z}, Q x y z → Q y z x
  swap : ∀ {x y z}, Q x y z → Q y x z
  ne : ∀ {x y z}, Q x y z → x ≠ y

lemma IsSym.ne' (h : IsSym Q) {x y z : α} (hq : Q x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨h.ne hq, (h.ne (h.rot (h.rot hq))).symm, h.ne (h.rot hq)⟩

lemma IsSym.exists_iff (h : IsSym Q) {x y z : α} :
    (∃ u ∈ ({x, y, z} : Finset α), ∃ v ∈ ({x, y, z} : Finset α), ∃ w ∈ ({x, y, z} : Finset α),
      Q u v w) ↔ Q x y z := by
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, hq⟩
    obtain ⟨h1, h2, h3⟩ := h.ne' hq
    simp only [mem_insert, mem_singleton] at hu hv hw
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact hq
      | exact h.rot hq
      | exact h.rot (h.rot hq)
      | exact h.swap hq
      | exact h.swap (h.rot hq)
      | exact h.swap (h.rot (h.rot hq))
  · intro hq; exact ⟨x, by simp, y, by simp, z, by simp, hq⟩

/-- The number of ordered triples carrying the relation `Q`. -/
noncomputable def ordCnt (Q : α → α → α → Prop) (S : Finset α) : ℕ :=
  #{t ∈ S ×ˢ S ×ˢ S | Q t.1 t.2.1 t.2.2}

lemma ordCnt_eq (h : IsSym Q) (S : Finset α) : ordCnt Q S = 6 * cnt Q S := by
  rw [ordCnt, cnt, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : α × α × α => ({t.1, t.2.1, t.2.2} : Finset α))
    (t := {T ∈ S.powersetCard 3 | ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, Q x y z})]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hS, h3⟩, hc⟩ := hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
    rw [h.exists_iff] at hc
    have : ({t ∈ {t ∈ S ×ˢ S ×ˢ S | Q t.1 t.2.1 t.2.2} |
        ({t.1, t.2.1, t.2.2} : Finset α) = {x, y, z}} : Finset (α × α × α)) =
        {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
      ext ⟨u, v, w⟩
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, hq⟩, he⟩
        obtain ⟨h1, h2, h3⟩ := h.ne' hq
        have hu : u ∈ ({x, y, z} : Finset α) := by rw [← he]; simp
        have hv : v ∈ ({x, y, z} : Finset α) := by rw [← he]; simp
        have hw : w ∈ ({x, y, z} : Finset α) := by rw [← he]; simp
        simp only [mem_insert, mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl <;> simp_all
      · have hx : x ∈ S := hS (by simp)
        have hy : y ∈ S := hS (by simp)
        have hz : z ∈ S := hS (by simp)
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨⟨hx, hy, hz⟩, hc⟩, rfl⟩
        · exact ⟨⟨⟨hx, hz, hy⟩, h.rot (h.swap hc)⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hy, hx, hz⟩, h.swap hc⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hy, hz, hx⟩, h.rot hc⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hz, hx, hy⟩, h.rot (h.rot hc)⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hz, hy, hx⟩, h.swap (h.rot hc)⟩, by ext; simp; tauto⟩
    rw [this]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · rintro ⟨u, v, w⟩ ht
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨hu, hv, hw⟩, hq⟩ := ht
    obtain ⟨h1, h2, h3⟩ := h.ne' hq
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨?_, Finset.card_eq_three.2 ⟨u, v, w, h1, h2, h3, rfl⟩⟩, h.exists_iff.2 hq⟩
    intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption

/-- The number of ordered pairs of `S` completing `z`. -/
noncomputable def deg (Q : α → α → α → Prop) (z : α) (S : Finset α) : ℕ :=
  #{t ∈ S ×ˢ S | Q z t.1 t.2}

lemma ordCnt_eq_sum (S : Finset α) :
    ordCnt Q S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if Q x y z then 1 else 0 := by
  rw [ordCnt, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_product _ _ _

lemma deg_eq_sum (z : α) (S : Finset α) :
    deg Q z S = ∑ x ∈ S, ∑ y ∈ S, if Q z x y then 1 else 0 := by
  rw [deg, Finset.card_filter, Finset.sum_product]

lemma ordCnt_eq_sum_deg (S : Finset α) : ordCnt Q S = ∑ x ∈ S, deg Q x S := by
  rw [ordCnt_eq_sum]; exact sum_congr rfl fun x _ => (deg_eq_sum x S).symm

lemma cnt_insert (h : IsSym Q) {z : α} {S : Finset α} (hz : z ∉ S) :
    2 * cnt Q (insert z S) = 2 * cnt Q S + deg Q z S := by
  have h1 : ∀ x y : α, ¬ Q x x y := fun x y hq => h.ne hq rfl
  have h2 : ∀ x y : α, ¬ Q x y x := fun x y hq => (h.ne' hq).2.1 rfl
  have e1 : ∀ x y : α, Q x z y ↔ Q z x y := fun x y => ⟨h.swap, h.swap⟩
  have e2 : ∀ x y : α, Q x y z ↔ Q z x y := fun x y =>
    ⟨fun hq => h.rot (h.rot hq), fun hq => h.rot hq⟩
  have h3 : ordCnt Q (insert z S) = ordCnt Q S + 3 * deg Q z S := by
    simp only [ordCnt_eq_sum, deg_eq_sum, Finset.sum_insert hz, h1, h2, e1, e2, ite_false,
      zero_add, Finset.sum_add_distrib, Finset.sum_const_zero]
    ring
  rw [ordCnt_eq h, ordCnt_eq h] at h3
  omega

lemma deg_insert_self (h : IsSym Q) {z : α} {S : Finset α} (hz : z ∉ S) :
    deg Q z (insert z S) = deg Q z S := by
  have h1 : ∀ x y : α, ¬ Q x x y := fun x y hq => h.ne hq rfl
  have h2 : ∀ x y : α, ¬ Q x y x := fun x y hq => (h.ne' hq).2.1 rfl
  simp only [deg_eq_sum, Finset.sum_insert hz, h1, h2, ite_false, zero_add, sum_const_zero]

lemma cnt_image {β : Type*} {Q' : β → β → β → Prop} (f : α ↪ β) (S : Finset α)
    (hf : ∀ x y z, Q' (f x) (f y) (f z) ↔ Q x y z) (h : IsSym Q) (h' : IsSym Q') :
    cnt Q' (S.map f) = cnt Q S := by
  have : ordCnt Q' (S.map f) = ordCnt Q S := by
    simp only [ordCnt_eq_sum, sum_map, hf]
  rw [ordCnt_eq h, ordCnt_eq h'] at this; omega

end Generic

/-! ### Targets -/

/-- Three ordered side lengths of a nondegenerate triangle and a set of positive scales. -/
structure Target where
  /-- the allowed scales -/
  L : Set ℝ
  /-- the shortest side -/
  a : ℝ
  /-- the middle side -/
  b : ℝ
  /-- the longest side -/
  c : ℝ
  pos : 0 < a
  hab : a ≤ b
  hbc : b ≤ c
  tri : c < a + b
  hL : ∀ t ∈ L, 0 < t

/-- The sides `dist x y`, `dist y z`, `dist z x` are `q.1`, `q.2.1`, `q.2.2` up to an allowed
scale. -/
def Mat (L : Set ℝ) (q : ℝ × ℝ × ℝ) (x y z : E) : Prop :=
  ∃ t ∈ L, dist x y = t * q.1 ∧ dist y z = t * q.2.1 ∧ dist z x = t * q.2.2

namespace Target

variable (τ : Target)

/-- The six orders of the sides. -/
noncomputable def sides : Finset (ℝ × ℝ × ℝ) :=
  {(τ.a, τ.b, τ.c), (τ.b, τ.c, τ.a), (τ.c, τ.a, τ.b),
    (τ.a, τ.c, τ.b), (τ.c, τ.b, τ.a), (τ.b, τ.a, τ.c)}

lemma card_sides : #τ.sides ≤ 6 := card_le_six

lemma mem_sides {q : ℝ × ℝ × ℝ} : q ∈ τ.sides ↔ q = (τ.a, τ.b, τ.c) ∨ q = (τ.b, τ.c, τ.a) ∨
    q = (τ.c, τ.a, τ.b) ∨ q = (τ.a, τ.c, τ.b) ∨ q = (τ.c, τ.b, τ.a) ∨ q = (τ.b, τ.a, τ.c) := by
  simp [sides]

/-- The ordered triple is a triangle of the target class. -/
def Q (x y z : E) : Prop := ∃ q ∈ τ.sides, Mat τ.L q x y z

lemma sides_pos {q : ℝ × ℝ × ℝ} (h : q ∈ τ.sides) : 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 := by
  have h1 := τ.pos
  have h2 := h1.trans_le τ.hab
  have h3 := h2.trans_le τ.hbc
  rcases τ.mem_sides.1 h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption,
    by assumption, by assumption⟩

lemma sides_tri {q : ℝ × ℝ × ℝ} (h : q ∈ τ.sides) :
    q.1 < q.2.1 + q.2.2 ∧ q.2.1 < q.2.2 + q.1 ∧ q.2.2 < q.1 + q.2.1 := by
  have h1 := τ.pos
  have h2 := τ.hab
  have h3 := τ.hbc
  have h4 := τ.tri
  rcases τ.mem_sides.1 h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith

lemma sides_rot {x y z : ℝ} (h : (x, y, z) ∈ τ.sides) : (y, z, x) ∈ τ.sides := by
  simp only [mem_sides, Prod.mk.injEq] at h ⊢; tauto

lemma sides_swap {x y z : ℝ} (h : (x, y, z) ∈ τ.sides) : (x, z, y) ∈ τ.sides := by
  simp only [mem_sides, Prod.mk.injEq] at h ⊢; tauto

lemma isSym : IsSym (τ.Q (E := E)) where
  rot := by
    rintro x y z ⟨⟨a, b, c⟩, hq, t, ht, h1, h2, h3⟩
    exact ⟨(b, c, a), τ.sides_rot hq, t, ht, h2, h3, h1⟩
  swap := by
    rintro x y z ⟨⟨a, b, c⟩, hq, t, ht, h1, h2, h3⟩
    exact ⟨(a, c, b), τ.sides_swap hq, t, ht, by rw [dist_comm]; exact h1,
      by rw [dist_comm]; exact h3, by rw [dist_comm]; exact h2⟩
  ne := by
    rintro x y z ⟨q, hq, t, ht, h1, h2, h3⟩ rfl
    rw [dist_self] at h1
    exact (mul_pos (τ.hL t ht) (τ.sides_pos hq).1).ne h1

lemma Q_noncollinear {x y z : E} (h : τ.Q x y z) : ¬ Collinear ℝ ({x, y, z} : Set E) := by
  obtain ⟨q, hq, t, ht, h1, h2, h3⟩ := h
  obtain ⟨s1, s2, s3⟩ := τ.sides_tri hq
  have ht := τ.hL t ht
  have m1 := mul_lt_mul_of_pos_left s1 ht
  have m2 := mul_lt_mul_of_pos_left s2 ht
  have m3 := mul_lt_mul_of_pos_left s3 ht
  rw [mul_add, ← h1, ← h2, ← h3] at m1 m2 m3
  intro hc
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · have := h.dist_add_dist; rw [dist_comm x z] at this; linarith
  · have := h.dist_add_dist; rw [dist_comm y x] at this; linarith
  · have := h.dist_add_dist; rw [dist_comm z y] at this; linarith

/-- The number of triangles of the target class. -/
noncomputable def N (S : Finset E) : ℕ := cnt (τ.Q (E := E)) S

lemma triangleCount_eq (S : Finset E) : triangleCount S τ.L τ.a τ.b τ.c = τ.N S := by
  unfold triangleCount N cnt
  refine congrArg card (filter_congr fun T hT => ?_)
  constructor
  · rintro ⟨-, x, hx, y, hy, z, hz, -, -, -, t, ht, h⟩
    exact ⟨x, hx, y, hy, z, hz, _, τ.mem_sides.2 (Or.inl rfl), t, ht, h⟩
  · rintro ⟨x, hx, y, hy, z, hz, hq⟩
    have hT3 := (mem_powersetCard.1 hT).2
    obtain ⟨h1, h2, h3⟩ := τ.isSym.ne' hq
    have e : T = {x, y, z} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
      · rw [hT3, card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩]
    refine ⟨by rw [e]; push_cast; exact τ.Q_noncollinear hq, ?_⟩
    obtain ⟨q, hq, t, ht, e1, e2, e3⟩ := hq
    have e1' := (dist_comm y x).trans e1
    have e2' := (dist_comm z y).trans e2
    have e3' := (dist_comm x z).trans e3
    rcases τ.mem_sides.1 hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨x, hx, y, hy, z, hz, h1, h2, h3, t, ht, e1, e2, e3⟩
    · exact ⟨z, hz, x, hx, y, hy, h2.symm, h3.symm, h1, t, ht, e3, e1, e2⟩
    · exact ⟨y, hy, z, hz, x, hx, h3, h1.symm, h2.symm, t, ht, e2, e3, e1⟩
    · exact ⟨y, hy, x, hx, z, hz, h1.symm, h3, h2, t, ht, e1', e3', e2'⟩
    · exact ⟨x, hx, z, hz, y, hy, h2, h1, h3.symm, t, ht, e3', e2', e1'⟩
    · exact ⟨z, hz, y, hy, x, hx, h3.symm, h2.symm, h1.symm, t, ht, e2', e1', e3'⟩

lemma ordCnt_eq_N (S : Finset E) : ordCnt (τ.Q (E := E)) S = 6 * τ.N S := ordCnt_eq τ.isSym S

/-- No set of the same size has more triangles of the target class. -/
def Ext (S : Finset E) : Prop := ∀ S' : Finset E, #S' = #S → τ.N S' ≤ τ.N S

/-- Replacing a point of a maximizing set does not increase its degree. -/
lemma Ext.deg_le {τ : Target} {S : Finset E} (h : τ.Ext S) {z z' : E} (hz : z ∈ S) (hz' : z' ∉ S) :
    deg τ.Q z' (S.erase z) ≤ deg τ.Q z S := by
  have h1 : z' ∉ S.erase z := fun h => hz' (mem_of_mem_erase h)
  have h2 := h (insert z' (S.erase z)) (by rw [card_insert_of_notMem h1, card_erase_add_one hz])
  have h3 := cnt_insert (Q := τ.Q (E := E)) τ.isSym h1
  have h4 := cnt_insert (Q := τ.Q (E := E)) τ.isSym (notMem_erase z S)
  have h5 := deg_insert_self (Q := τ.Q (E := E)) τ.isSym (notMem_erase z S)
  rw [insert_erase hz] at h4 h5
  unfold N at h2
  omega

end Target

end ErdosPurdyTriangleShapes
