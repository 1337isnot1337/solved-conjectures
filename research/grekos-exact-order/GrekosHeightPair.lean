import GrekosSixLift
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Endpoint weights of two opposite tuples

At a common valid low location a long type supplies distinct occurrences
of all its positions across the two tuples. We use this injection as the
input from the low construction. Positions are indexed separately even
when the terms coincide.
-/

namespace GrekosHeight
open Finset
open scoped Pointwise

variable {p m C L : ℕ}

/-- A tuple after removal of the compulsory copy of the mark. The fields
are the weights of minus delta in the lower and upper endpoints. -/
structure Tuple (p : ℕ) where
  full : Finset (Fin p)
  lower : Fin p → ℕ
  upper : Fin p → ℕ

/-- A full occurrence has zero endpoint weights. For a bare witness
one may assign both weight fields identically zero. -/
def Tuple.Bounded (x : Tuple p) (C : ℕ) : Prop :=
  ∀ i, x.lower i ≤ C ∧ x.upper i ≤ C ∧
    (i ∈ x.full → x.lower i = 0 ∧ x.upper i = 0)

/-- A one-sided row inherits at most one of the aggregate endpoint
weights. A full profile or a boundary replaced by L/2 contributes zero. -/
def Tuple.Inherits (x : Tuple p) (a : ℕ) : Prop :=
  a = 0 ∨ a = ∑ i, x.lower i ∨ a = ∑ i, x.upper i

/-- A local long type of length m+1 occurs across two p-tuples. -/
def Forced (m : ℕ) (x y : Tuple p) : Prop :=
  ∃ f : Fin (m+1) → Fin p ⊕ Fin p, Function.Injective f ∧
    ∀ i, f i ∈ x.full.disjSum y.full

variable {x y : Tuple p} {a b : ℕ}

/-- The forced type occupies at least two positions on each side.
Together the two tuples have at most m-3 positions outside it. -/
theorem Forced.counts (rows : Forced m x y) (arity : p + 1 = m) :
    2 ≤ x.full.card ∧ 2 ≤ y.full.card ∧ x.fullᶜ.card + y.fullᶜ.card ≤ m-3 := by
  obtain ⟨f,inj,slots⟩ := rows
  have sub : univ.image f ⊆ x.full.disjSum y.full := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact slots i
  have many := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, card_disjSum] at many
  have left := card_le_univ x.full
  have right := card_le_univ y.full
  rw [Fintype.card_fin] at left right
  rw [card_compl, card_compl, Fintype.card_fin]
  omega

private theorem sum_cap {f : Fin p → ℕ} {s : Finset (Fin p)}
    (cap : ∀ i, f i ≤ C) (vanish : ∀ i ∈ s, f i = 0) :
    ∑ i, f i ≤ sᶜ.card * C := by
  rw [← sum_add_sum_compl s, sum_eq_zero vanish, zero_add]
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    sum_le_card_nsmul sᶜ f C (fun i _ => cap i)

private theorem inherited_cap (cap : x.Bounded C) (source : x.Inherits a) :
    a ≤ x.fullᶜ.card * C := by
  rcases source with rfl | rfl | rfl
  · exact Nat.zero_le _
  · exact sum_cap (fun i => (cap i).1) (fun i hi => ((cap i).2.2 hi).1)
  · exact sum_cap (fun i => (cap i).2.1) (fun i hi => ((cap i).2.2 hi).2)

/-- Joint bound for opposite guarded rows, including either zero weight. -/
theorem joint_bound (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) (right : y.Inherits b) :
    a + b ≤ (m-3) * C := by
  refine (Nat.add_le_add (inherited_cap cx left) (inherited_cap cy right)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right C (rows.counts arity).2.2

/-- Either endpoint of a complementary tuple can be used with the same row. -/
theorem complementary_bounds (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) :
    a + ∑ i, y.lower i ≤ (m-3) * C ∧ a + ∑ i, y.upper i ≤ (m-3) * C :=
  ⟨joint_bound rows arity cx cy left (.inr (.inl rfl)),
   joint_bound rows arity cx cy left (.inr (.inr rfl))⟩

/-- At order four every occurrence is full and both inherited weights
vanish. A different direct mark would leave a fixed position after removing b. -/
theorem order_four {x y : Tuple 2} (rows : Forced 3 x y)
    (cx : x.Bounded C) (cy : y.Bounded C) (left : x.Inherits a) (right : y.Inherits b)
    {α : Type*} {c mark : α} (retained : c ≠ mark → ∃ i, i ∉ x.full) :
    x.full = univ ∧ y.full = univ ∧ a = 0 ∧ b = 0 ∧ c = mark := by
  obtain ⟨hx,hy,_⟩ := rows.counts rfl
  have ax := eq_univ_of_card x.full (le_antisymm (card_le_univ _) (by simpa using hx))
  have ay := eq_univ_of_card y.full (le_antisymm (card_le_univ _) (by simpa using hy))
  have zero := joint_bound rows rfl cx cy left right
  simp only [Nat.sub_self, zero_mul] at zero
  refine ⟨ax, ay, by omega, by omega, ?_⟩
  by_contra ne
  obtain ⟨i,hi⟩ := retained ne
  exact hi (ax.symm ▸ mem_univ i)

/-- The forced full positions in the complementary tuple give width
at least 2L. Already one full slot fills the gaps of the other ranges. -/
theorem complementary_heights (rows : Forced m x y) (arity : p + 1 = m)
    {S : Fin p → Set ℕ} {lo hi : Fin p → ℕ}
    (bounds : ∀ i, S i ⊆ Set.Icc (lo i) (hi i))
    (ends : ∀ i, lo i ∈ S i ∧ hi i ∈ S i)
    (cap : ∀ i, hi i ≤ L) (full : ∀ i ∈ y.full, S i = Set.Icc 0 L) :
    (∑ i, lo i) + 2 * L ≤ ∑ i, hi i ∧
    ∀ n ∈ Set.Icc (∑ i, lo i) (∑ i, hi i),
      ∃ f : Fin p → ℕ, (∀ i, f i ∈ S i) ∧ ∑ i, f i = n := by
  have same (i) (h : i ∈ y.full) : lo i = 0 ∧ hi i = L := by
    have ha : 0 ∈ S i := by rw [full i h]; exact ⟨le_rfl, Nat.zero_le _⟩
    have hb : L ∈ S i := by rw [full i h]; exact ⟨Nat.zero_le _, le_rfl⟩
    exact ⟨Nat.eq_zero_of_le_zero (bounds i ha).1, le_antisymm (cap i) (bounds i hb).2⟩
  have two := (rows.counts arity).2.1
  constructor
  · have profit : ∀ i ∈ univ, lo i + (if i ∈ y.full then L else 0) ≤ hi i := by
      intro i _
      by_cases h : i ∈ y.full
      · rw [ite_eq_left h, (same i h).1, (same i h).2, zero_add]
      rw [ite_eq_right h, add_zero]
      exact (bounds i (ends i).1).2
    have total := sum_le_sum profit
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, Nat.cast_id] at total
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right L two) _).trans total
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < y.full.card by omega)
  have whole : S j = Set.Icc (lo j) (hi j) := by
    rw [(same j hj).1, (same j hj).2, full j hj]
  intro n h
  have mem : n ∈ ∑ i, S i := by
    rw [GrekosExact.sum_lift_ranges (mem_univ j) whole (H := L)
      (by rw [(same j hj).1, (same j hj).2]; omega)]
    · exact h
    intro i _ _
    refine ⟨bounds i, (ends i).1, (ends i).2, ?_⟩
    intro z _ lt
    exact ⟨hi i, (ends i).2, lt, (cap i).trans (Nat.le_add_left L z)⟩
  simpa only [exists_prop] using (Set.mem_fintype_sum S n).mp mem

end GrekosHeight
