import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Isosceles triangles determined by a finite point set: definitions and double counting

`triangleCount S` is the number of unordered noncollinear triples of points of `S` with at least
two equal side lengths; an equilateral triangle counts once.  `equalSidesCount S` also counts the
collinear triples whose middle point is the midpoint of the other two.  Both are instances of
`cnt b S`, and most of the argument is carried out for both conventions at once.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Euclidean `d`-space. -/
abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Some point of `T` is equidistant from two other distinct points of `T`. -/
def HasEqualSides (T : Finset E) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y = dist x z

/-- The number of unordered noncollinear triples of points of `S` with two equal sides. -/
noncomputable def triangleCount (S : Finset E) : ℕ :=
  #{T ∈ S.powersetCard 3 | HasEqualSides T ∧ ¬ Collinear ℝ (T : Set E)}

/-- The number of unordered triples of distinct points of `S` with two equal distances, including
the collinear triples formed by two points and their midpoint. -/
noncomputable def equalSidesCount (S : Finset E) : ℕ :=
  #{T ∈ S.powersetCard 3 | HasEqualSides T}

/-- The triple `T` is counted: two equal sides, and noncollinear unless `b` holds. -/
def Counted (b : Prop) (T : Finset E) : Prop :=
  HasEqualSides T ∧ (b ∨ ¬ Collinear ℝ (T : Set E))

/-- The common generalization of the two counts. -/
noncomputable def cnt (b : Prop) (S : Finset E) : ℕ :=
  #{T ∈ S.powersetCard 3 | Counted b T}

lemma cnt_false (S : Finset E) : cnt False S = triangleCount S := by
  simp [cnt, triangleCount, Counted]

lemma cnt_true (S : Finset E) : cnt True S = equalSidesCount S := by
  simp [cnt, equalSidesCount, Counted]

/-- An ordered counted triple. -/
def Tri (b : Prop) (x y z : E) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ Counted b ({x, y, z} : Finset E)

lemma Tri.rot {b : Prop} {x y z : E} (h : Tri b x y z) : Tri b y z x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h3, h1.symm, h2.symm, ?_⟩
  have : ({y, z, x} : Finset E) = {x, y, z} := by ext; simp; tauto
  rwa [this]

lemma Tri.swap {b : Prop} {x y z : E} (h : Tri b x y z) : Tri b y x z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.symm, h3, h2, ?_⟩
  have : ({y, x, z} : Finset E) = {x, y, z} := by ext; simp; tauto
  rwa [this]

lemma hasEqualSides_iff {x y z : E} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    HasEqualSides ({x, y, z} : Finset E) ↔
      dist x y = dist x z ∨ dist y x = dist y z ∨ dist z x = dist z y := by
  constructor
  · rintro ⟨a, ha, c, hc, e, he, h4, h5, h6, h⟩
    simp only [mem_insert, mem_singleton] at ha hc he
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      rcases he with rfl | rfl | rfl <;> simp_all
  · rintro (h | h | h)
    · exact ⟨x, by simp, y, by simp, z, by simp, h1, h2, h3, h⟩
    · exact ⟨y, by simp, x, by simp, z, by simp, h1.symm, h3, h2, h⟩
    · exact ⟨z, by simp, x, by simp, y, by simp, h2.symm, h3.symm, h1, h⟩

/-- The number of ordered counted triples in `S`. -/
noncomputable def ordCnt (b : Prop) (S : Finset E) : ℕ :=
  #{t ∈ S ×ˢ S ×ˢ S | Tri b t.1 t.2.1 t.2.2}

lemma ordCnt_eq (b : Prop) (S : Finset E) : ordCnt b S = 6 * cnt b S := by
  rw [ordCnt, cnt, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : E × E × E => ({t.1, t.2.1, t.2.2} : Finset E))
    (t := {T ∈ S.powersetCard 3 | Counted b T})]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨hS, h3⟩, hc⟩ := hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
    have : ({t ∈ {t ∈ S ×ˢ S ×ˢ S | Tri b t.1 t.2.1 t.2.2} |
        ({t.1, t.2.1, t.2.2} : Finset E) = {x, y, z}} : Finset (E × E × E)) =
        {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
      ext ⟨u, v, w⟩
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, h1, h2, h3, -⟩, he⟩
        have hu : u ∈ ({x, y, z} : Finset E) := by rw [← he]; simp
        have hv : v ∈ ({x, y, z} : Finset E) := by rw [← he]; simp
        have hw : w ∈ ({x, y, z} : Finset E) := by rw [← he]; simp
        simp only [mem_insert, mem_singleton] at hu hv hw
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl <;> simp_all
      · have hx : x ∈ S := hS (by simp)
        have hy : y ∈ S := hS (by simp)
        have hz : z ∈ S := hS (by simp)
        have T0 : Tri b x y z := ⟨hxy, hxz, hyz, hc⟩
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨⟨hx, hy, hz⟩, T0⟩, rfl⟩
        · exact ⟨⟨⟨hx, hz, hy⟩, T0.swap.rot⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hy, hx, hz⟩, T0.swap⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hy, hz, hx⟩, T0.rot⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hz, hx, hy⟩, T0.rot.rot⟩, by ext; simp; tauto⟩
        · exact ⟨⟨⟨hz, hy, hx⟩, T0.rot.swap⟩, by ext; simp; tauto⟩
    rw [this]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · rintro ⟨u, v, w⟩ h
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at h
    obtain ⟨⟨hu, hv, hw⟩, h1, h2, h3, h4⟩ := h
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨?_, Finset.card_eq_three.2 ⟨u, v, w, h1, h2, h3, rfl⟩⟩, h4⟩
    intro a; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption

/-- The number of ordered pairs of `S` forming a counted triple with `z`. -/
noncomputable def deg (b : Prop) (z : E) (S : Finset E) : ℕ :=
  #{t ∈ S ×ˢ S | Tri b z t.1 t.2}

lemma card_filter_prod_eq_sum {α β : Type*} (S : Finset α) (T : Finset β) (P : α → β → Prop) :
    #{t ∈ S ×ˢ T | P t.1 t.2} = ∑ x ∈ S, #{y ∈ T | P x y} := by
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm

lemma ordCnt_eq_sum (b : Prop) (S : Finset E) :
    ordCnt b S = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if Tri b x y z then 1 else 0 := by
  rw [ordCnt, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_product _ _ _

lemma deg_eq_sum (b : Prop) (z : E) (S : Finset E) :
    deg b z S = ∑ x ∈ S, ∑ y ∈ S, if Tri b z x y then 1 else 0 := by
  rw [deg, Finset.card_filter, Finset.sum_product]

lemma ordCnt_insert (b : Prop) {z : E} {S : Finset E} (hz : z ∉ S) :
    ordCnt b (insert z S) = ordCnt b S + 3 * deg b z S := by
  have h1 : ∀ x y : E, ¬ Tri b x x y := fun x y h => h.1 rfl
  have h2 : ∀ x y : E, ¬ Tri b x y x := fun x y h => h.2.1 rfl
  have e1 : ∀ x y : E, Tri b x z y ↔ Tri b z x y := fun x y => ⟨Tri.swap, Tri.swap⟩
  have e2 : ∀ x y : E, Tri b x y z ↔ Tri b z x y := fun x y =>
    ⟨fun h => h.rot.rot, fun h => h.rot⟩
  simp only [ordCnt_eq_sum, deg_eq_sum, Finset.sum_insert hz, h1, h2, e1, e2, ite_false,
    zero_add, Finset.sum_add_distrib, Finset.sum_const_zero]
  ring

lemma cnt_insert (b : Prop) {z : E} {S : Finset E} (hz : z ∉ S) :
    2 * cnt b (insert z S) = 2 * cnt b S + deg b z S := by
  have := ordCnt_insert b hz
  rw [ordCnt_eq, ordCnt_eq] at this
  omega

/-! ### The closed forms -/

/-- `J(m) = m + ⌊m/2⌋`. -/
def J (m : ℕ) : ℤ := (m : ℤ) + (m : ℤ) / 2

/-- `T(c) = c⌊(c-1)/2⌋ - (2c/3)·1[c ≡ 3 mod 6]`. -/
def T (c : ℕ) : ℤ :=
  (c : ℤ) * (((c : ℤ) - 1) / 2) - (if c % 6 = 3 then 2 * (c : ℤ) / 3 else 0)

/-- `B(c) = C(c,3) - T(c)`: the least number of uncounted triples of `c` points of a circle. -/
def B (c : ℕ) : ℤ := (c.choose 3 : ℤ) - T c

/-- `B₀(c) = B(c) + 1[c ≡ 2 mod 6]`: for `c ≥ 8`, the same loss including triples with the center. -/
def B₀ (c : ℕ) : ℤ := B c + (if c % 6 = 2 then 1 else 0)

/-- The three-dimensional score `m C(c,2) + c J(m) + T(c)`. -/
def spatialScore (c m : ℕ) : ℤ := (m : ℤ) * (c.choose 2 : ℤ) + (c : ℤ) * J m + T c

/-- The loss in dimension `2p` for circle sizes `c`. -/
def evenLoss {p : ℕ} (c : Fin p → ℕ) : ℤ := ∑ i, B₀ (c i)

/-- The loss in dimension `2p+1` for circle sizes `c` and `m` points on the line. -/
def oddLoss {p : ℕ} (c : Fin p → ℕ) (m : ℕ) : ℤ :=
  (∑ i, B (c i)) + (m.choose 3 : ℤ) + (∑ i, (c i : ℤ)) * ((m.choose 2 : ℤ) - J m)

end ErdosPurdyIsoscelesTriangles
