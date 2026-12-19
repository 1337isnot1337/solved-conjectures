import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
Eventual uniqueness, Question 5.1 of van Doorn, Liu and Tang.
The counts include zero. A square of side m pays for all the initial
exceptions, without assuming any coverage or uniqueness below m.
-/

namespace EventualComplement

open Finset
open scoped Classical
noncomputable section

def seg (A : Set ℕ) (n : ℕ) := (range (n+1)).filter (· ∈ A)

@[simp] theorem mem_seg {A : Set ℕ} {n a : ℕ} : a ∈ seg A n ↔ a ∈ A ∧ a ≤ n := by
  simp only [seg, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

def count (A : Set ℕ) (n : ℕ) := (seg A n).card

theorem mono (A : Set ℕ) : Monotone (count A) := by
  intro n m h
  exact card_le_card fun _ ha => mem_seg.mpr
    ⟨(mem_seg.mp ha).1, (mem_seg.mp ha).2.trans h⟩

theorem many {A : Set ℕ} (h : A.Infinite) (k : ℕ) : ∃ n, k ≤ count A n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨a, ha, hgt⟩ := h.exists_gt n
    have hs : seg A n ⊂ seg A a := by
      refine ⟨fun x hx => mem_seg.mpr ⟨(mem_seg.mp hx).1, (mem_seg.mp hx).2.trans hgt.le⟩, ?_⟩
      intro hsub
      exact hgt.not_ge (mem_seg.mp (hsub (mem_seg.mpr ⟨ha, le_rfl⟩))).2
    exact ⟨a, Nat.succ_le_of_lt (lt_of_le_of_lt hn (card_lt_card hs))⟩

/-- The two functions choose the representation of each large integer. -/
structure Data (A B : Set ℕ) (m : ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  am : ∀ n, m ≤ n → a n ∈ A
  bm : ∀ n, m ≤ n → b n ∈ B
  sum : ∀ n, m ≤ n → a n + b n = n
  unique : ∀ {x y x' y'}, x ∈ A → y ∈ B → x' ∈ A → y' ∈ B →
    m ≤ x+y → x+y = x'+y' → x = x' ∧ y = y'

variable {A B : Set ℕ} {m : ℕ} (d : Data A B m)

theorem data_of_unique
    (h : ∀ n ≥ m, ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n) :
    Nonempty (Data A B m) := by
  let f := fun n => if hn : m ≤ n then (h n hn).choose else (0, 0)
  have hf (n : ℕ) (hn : m ≤ n) : (f n).1 ∈ A ∧ (f n).2 ∈ B ∧ (f n).1 + (f n).2 = n := by
    simp only [f, dite_eq_left hn]
    exact (h n hn).choose_spec.1
  refine ⟨⟨fun n => (f n).1, fun n => (f n).2, fun n hn => (hf n hn).1,
    fun n hn => (hf n hn).2.1, fun n hn => (hf n hn).2.2, ?_⟩⟩
  intro x y x' y' hx hy hx' hy' hl he
  have hp : (x,y) = (x',y') := (h _ hl).unique ⟨hx, hy, rfl⟩ ⟨hx', hy', he.symm⟩
  exact Prod.mk.inj hp

include d

theorem rectangle {u v N : ℕ} (h : ∀ x ∈ seg A u, ∀ y ∈ seg B v, x + y ≤ N) :
    count A u * count B v ≤ N + 1 + m*m := by
  let T := seg A u ×ˢ seg B v
  let P := fun z : ℕ × ℕ => m ≤ z.1 + z.2
  have good : (T.filter P).card ≤ (range (N+1)).card := by
    apply card_le_card_of_injOn (fun z => z.1 + z.2)
    · intro z hz
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_range.mpr (Nat.lt_succ_of_le (h _ hx _ hy))
    intro p hp q hq he
    obtain ⟨hp', hl⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp'
    obtain ⟨hx', hy'⟩ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (d.unique (mem_seg.mp hx).1 (mem_seg.mp hy).1
      (mem_seg.mp hx').1 (mem_seg.mp hy').1 hl he).1
      (d.unique (mem_seg.mp hx).1 (mem_seg.mp hy).1
        (mem_seg.mp hx').1 (mem_seg.mp hy').1 hl he).2
  have bad : (T.filter (fun z => ¬P z)).card ≤ (range m ×ˢ range m).card := by
    apply card_le_card
    intro z hz
    have hh : ¬m ≤ z.1 + z.2 := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hh := Nat.add_le_add good bad
  rw [card_filter_add_card_filter_not] at hh
  simpa only [T, card_range, card_product, count] using hh

theorem box (u v : ℕ) : count A u * count B v ≤ u + v + 1 + m*m :=
  rectangle d fun _ hx _ hy => Nat.add_le_add (mem_seg.mp hx).2 (mem_seg.mp hy).2

theorem coverage (n : ℕ) : n+1 ≤ count A n * count B n + m := by
  have h : (Icc m n).card ≤ (seg A n ×ˢ seg B n).card := by
    apply card_le_card_of_injOn (fun i => (d.a i, d.b i))
    · intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      have hs := d.sum i hl
      exact mem_product.mpr ⟨mem_seg.mpr ⟨d.am i hl, by change d.a i ≤ n; omega⟩,
        mem_seg.mpr ⟨d.bm i hl, by change d.b i ≤ n; omega⟩⟩
    intro i hi j hj e
    have h1 := d.sum i (mem_Icc.mp hi).1
    have h2 := d.sum j (mem_Icc.mp hj).1
    obtain ⟨ha, hb⟩ := Prod.mk.inj e
    omega
  rw [Nat.card_Icc, card_product] at h
  unfold count
  omega

end
end EventualComplement
