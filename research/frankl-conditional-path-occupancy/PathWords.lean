import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite path counts for conditional occupancy

Use a bit at each vertex and one sentinel bit at each boundary. Selection
is equivalent to both neighbors being absent. A final predicate on the
last bit handles the remaining exterior condition after fixing the first.
-/

namespace PathOccupancy
open Finset

abbrev Word (n : ℕ) := Fin n → Bool

def push {n : ℕ} (x : Bool) (s : Word n) : Word (n+1) := Fin.cons x s

@[simp] theorem push_zero {n : ℕ} (x : Bool) (s : Word n) : push x s 0 = x :=
  Fin.cons_zero ..

@[simp] theorem push_succ {n : ℕ} (x : Bool) (s : Word n) (i : Fin n) :
    push x s i.succ = s i := Fin.cons_succ ..

/-- Path positions start at one. Position zero and positions past the end
give the bits for external domination of the first and last vertex. -/
def bit {n : ℕ} (s : Word n) (a b : Bool) (i : ℕ) :=
  if i = 0 then a else if h : i-1 < n then s ⟨i-1,h⟩ else b

theorem bit_push {n : ℕ} (s : Word n) (a b x : Bool) (i : ℕ) :
    bit (push x s) a b (i+1) = bit s x b i := by
  cases i with
  | zero => simp [bit,show (⟨0,by omega⟩ : Fin (n+1)) = 0 from rfl]
  | succ i =>
    by_cases h : i < n
    · have e : (⟨i+1,by omega⟩ : Fin (n+1)) = (⟨i,h⟩ : Fin n).succ := rfl
      simp only [bit,Nat.add_one_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.succ_lt_succ_iff,h,e,push_succ]
    simp [bit,h]

/-- k = 0 counts all completions. A positive in-range k requires selection there. -/
def Valid {n : ℕ} (a b : Bool) (g : Bool → Bool) (k : ℕ) (s : Word (n+1)) : Prop :=
  (∀ i, s i = !(bit s a b i.val || bit s a b (i.val+2)) ∧
      (k = i.val+1 → s i = true)) ∧ g (s (Fin.last n)) = true

theorem valid_push {n : ℕ} (a b x : Bool) (g : Bool → Bool) (k : ℕ) (s : Word (n+1)) :
    Valid a b g k (push x s) ↔
      (x = !(a || s 0) ∧ (k = 1 → x = true)) ∧ Valid x b g (k-1) s := by
  have t : bit s x b 1 = s 0 := by
    simp [bit,show (⟨0,by omega⟩ : Fin (n+1)) = 0 from rfl]
  have h (i : Fin (n+1)) : k = i.val+1+1 ↔ k-1 = i.val+1 := by omega
  have u : bit (push x s) a b 0 = a := rfl
  unfold Valid
  rw [Fin.forall_fin_succ,show Fin.last (n+1) = (Fin.last n).succ from rfl]
  have u2 : bit (push x s) a b (0+2) = s 0 := (bit_push s a b x 1).trans t
  have us (i : Fin (n+1)) : bit (push x s) a b (i.val+1+2) = bit s x b (i.val+2) :=
    bit_push s a b x (i.val+2)
  simp only [push_zero,Fin.val_zero,u,u2,push_succ,Fin.val_succ,us,bit_push,h,and_assoc]

theorem split_words (n : ℕ) (f : Word (n+1) → ℕ) :
    ∑ s, f s = (∑ s, f (push true s)) + ∑ s, f (push false s) := by
  rw [← (Fin.consEquiv (n := n) fun _ => Bool).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

/-- Number of ways to finish a word with n bits left to choose.
The two current bits are the preceding bit and the bit at hand. -/
def count (b : Bool) (g : Bool → Bool) : ℕ → ℕ → Bool → Bool → ℕ
  | 0,k,a,x => if (x = !(a || b) ∧ (k = 1 → x = true)) ∧ g x = true then 1 else 0
  | n+1,k,a,x =>
    (if x = !(a || true) ∧ (k = 1 → x = true) then count b g n (k-1) x true else 0) +
    (if x = !(a || false) ∧ (k = 1 → x = true) then count b g n (k-1) x false else 0)

open scoped Classical in
theorem count_eq (b : Bool) (g : Bool → Bool) (n k : ℕ) (a x : Bool) :
    (∑ s : Word n, if Valid a b g k (push x s) then 1 else 0) = count b g n k a x := by
  induction n generalizing k a x with
  | zero =>
    rw [Fintype.sum_unique]
    simp [Valid,count,Fin.forall_fin_one,bit]
  | succ n ih =>
    rw [split_words,count]
    have part (y : Bool) :
        (∑ s : Word n, if Valid a b g k (push x (push y s)) then 1 else 0) =
        if x = !(a || y) ∧ (k = 1 → x = true) then count b g n (k-1) x y else 0 := by
      simp only [valid_push,push_zero,ite_and]
      split
      · split
        · exact ih _ _ _
        exact Finset.sum_const_zero
      exact Finset.sum_const_zero
    exact congrArg₂ (· + ·) (part true) (part false)

def total (n k : ℕ) (a b : Bool) (E : Bool → Bool → Bool) : ℕ :=
  count b (E true) n k a true + count b (E false) n k a false

open scoped Classical in
theorem total_eq (n k : ℕ) (a b : Bool) (E : Bool → Bool → Bool) :
    (univ.filter (fun s : Word (n+1) => Valid a b (E (s 0)) k s)).card =
    total n k a b E := by
  rw [card_filter,split_words]
  simp only [push_zero,count_eq,total]

/-- Four bits specify the exterior domination test on the two ends. -/
def table (u v w z : Bool) (x y : Bool) : Bool :=
  if x then (if y then z else w) else (if y then v else u)

def Increasing (u v w z : Bool) : Prop :=
  (u = true → v = true ∧ w = true) ∧ (v = true ∨ w = true → z = true)

instance (u v w z : Bool) : Decidable (Increasing u v w z) := by
  unfold Increasing
  infer_instance

set_option maxHeartbeats 1800000 in
theorem eleven_table (a b u v w z : Bool) (h : Increasing u v w z) :
    let t := fun k => total 10 k a b (table u v w z)
    2 * t 4 ≤ t 0 ∧ 2 * t 5 ≤ t 0 := by
  revert h a b u v w z
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem fourteen_table (a b u v w z : Bool) (h : Increasing u v w z) :
    let t := fun k => total 13 k a b (table u v w z)
    37 * t 7 ≤ 16 * t 0 ∧ 37 * t 8 ≤ 16 * t 0 := by
  revert h a b u v w z
  decide +kernel

theorem count_adjacent (b : Bool) (g : Bool → Bool) (n k : ℕ) :
    count b g n k true true = 0 := by
  cases n <;> simp [count]

theorem count_empty (a b x : Bool) (n k : ℕ) :
    count b (fun _ => false) n k a x = 0 := by
  induction n generalizing k a x with
  | zero => simp [count]
  | succ n ih => simp [count,ih]

/-- Condition on the first bit. The two resulting endpoint tests on the
shorter path are still increasing. When the first bit is one the next is
already forced to zero by the left sentinel of the shorter path. -/
theorem remove_first (n k : ℕ) (hk : k ≠ 1) (a b u v w z : Bool) :
    total (n+1) k a b (table u v w z) =
      total n (k-1) true b (table (!a && w) (!a && z) (!a && w) (!a && z)) +
      total n (k-1) false b (table (a && u) (a && v) u v) := by
  have zero (l r : Bool) : table false false l r false = fun _ => false := by
    funext x
    cases x <;> rfl
  cases a <;> simp [total,count,zero,hk,count_empty,count_adjacent] <;> rfl

/-- Positions n-6 and n-5 in a path of n+1 vertices, counted from one. -/
def Bound (n p q : ℕ) : Prop :=
  ∀ a b u v w z, Increasing u v w z →
    let t := fun k => total n k a b (table u v w z)
    q * t (n-6) ≤ p * t 0 ∧ q * t (n-5) ≤ p * t 0

theorem propagate {n p q : ℕ} (h : Bound n p q) (hn : 10 ≤ n) :
    Bound (n+1) p q := by
  intro a b u v w z inc
  have fst := h true b (!a && w) (!a && z) (!a && w) (!a && z) (by
    cases a <;> simp [Increasing] at inc ⊢
    all_goals tauto)
  have snd := h false b (a && u) (a && v) u v (by
    cases a <;> simp [Increasing] at inc ⊢
    all_goals tauto)
  dsimp
  rw [remove_first n _ (by omega), remove_first n 0 (by decide),
    remove_first n (n+1-5) (by omega)]
  simp only [Nat.mul_add, Nat.zero_sub,show n+1-6-1 = n-6 by omega,
    show n+1-5-1 = n-5 by omega]
  exact ⟨Nat.add_le_add fst.1 snd.1,Nat.add_le_add fst.2 snd.2⟩

theorem half_bound {n : ℕ} (hn : 10 ≤ n) : Bound n 1 2 := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro a b u v w z h
    simpa using eleven_table a b u v w z h
  | succ n hn ih => exact propagate ih hn

theorem strict_bound {n : ℕ} (hn : 13 ≤ n) : Bound n 16 37 := by
  induction n,hn using Nat.le_induction with
  | base => exact fourteen_table
  | succ n hn ih => exact propagate ih (by omega)

end PathOccupancy
