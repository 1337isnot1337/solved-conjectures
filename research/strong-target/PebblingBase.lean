import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Lattice.Nat

/-!
# Strong Target pebbling

All configurations, including demands, have nonnegative integer entries.
A legal step uses two pebbles from the source, keeping the rest unchanged.
-/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {C D E F : V → ℕ} {x y z : V}

def unitAt (x : V) : V → ℕ := fun z => if z = x then 1 else 0

def stack (x : V) (t : ℕ) : V → ℕ := fun z => if z = x then t else 0

def twice (C : V → ℕ) : V → ℕ := fun z => 2 * C z

@[simp] theorem twice_apply (C : V → ℕ) (x : V) : twice C x = 2 * C x := rfl

@[simp] theorem unit_self (x : V) : unitAt x x = 1 := by simp [unitAt]

theorem twice_add (A B : V → ℕ) : twice (A + B) = twice A + twice B := by
  ext x
  simp [Nat.mul_add]

/-- Distinctness is part of "outside the closed neighbourhood".
The two outside vertices may coincide. -/
def Common (G : SimpleGraph V) : Prop :=
  ∀ u v w, v ≠ u → ¬ G.Adj u v → w ≠ u → ¬ G.Adj u w →
    ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z

/-- A finite sequence of ordinary moves, ending at a configuration covering D. -/
inductive Solves (G : SimpleGraph V) : (V → ℕ) → (V → ℕ) → Prop where
  | done {A B} (h : B ≤ A) : Solves G A B
  | step {A B : V → ℕ} {x y : V} (e : G.Adj x y)
      (h : Solves G (A + unitAt y) B) : Solves G (A + twice (unitAt x)) B

theorem Solves.extra (s : Solves G C D) (h : F ≤ E) : Solves G (C + E) (D + F) := by
  induction s with
  | done b => exact .done (fun i => Nat.add_le_add (b i) (h i))
  | @step A B x y e _ ih =>
    rw [add_right_comm]
    apply Solves.step e
    rwa [add_right_comm]

theorem Solves.add (s : Solves G C D) (t : Solves G E F) : Solves G (C + E) (D + F) := by
  induction s with
  | done b =>
    rw [add_comm, add_comm _ F]
    exact t.extra b
  | @step A B x y e _ ih =>
    rw [add_right_comm]
    apply Solves.step e
    rwa [add_right_comm]

theorem Solves.direct (e : G.Adj x y) : Solves G (twice (unitAt x)) (unitAt y) := by
  simpa using (Solves.step (A := 0) (B := unitAt y) e (.done (by simp)))

theorem one_pair (h : x = z ∨ G.Adj z x) : Solves G (twice (unitAt x)) (unitAt z) := by
  rcases h with rfl|e
  · exact .done fun i => by simp; omega
  exact .direct e.symm

/-- Two arbitrary pairs deliver one pebble. The pairs may start at the same vertex. -/
theorem two_pairs (c : Common G) (x y z : V) :
    Solves G (twice (unitAt x) + twice (unitAt y)) (unitAt z) := by
  by_cases hx : x = z ∨ G.Adj z x
  · simpa using (one_pair hx).extra (show (0 : V → ℕ) ≤ twice (unitAt y) from fun _ => Nat.zero_le _)
  by_cases hy : y = z ∨ G.Adj z y
  · rw [add_comm]
    simpa using (one_pair hy).extra (show (0 : V → ℕ) ≤ twice (unitAt x) from fun _ => Nat.zero_le _)
  push Not at hx hy
  obtain ⟨w, zw, xw, yw⟩ := c z x y hx.1 hx.2 hy.1 hy.2
  rw [add_comm]
  apply Solves.step xw
  rw [add_comm]
  apply Solves.step yw
  have e : unitAt w + unitAt w = twice (unitAt w) := by ext; simp [two_mul]
  rw [e]
  exact .direct zw.symm

variable [Fintype V]

def mass (C : V → ℕ) : ℕ := ∑ x, C x

def supp (D : V → ℕ) : ℕ := #{x | 0 < D x}

@[simp] theorem mass_unit (x : V) : mass (unitAt x) = 1 := by
  simp [mass, unitAt]

@[simp] theorem mass_stack (x : V) (t : ℕ) : mass (stack x t) = t := by
  simp [mass, stack]

@[simp] theorem mass_add (C D : V → ℕ) : mass (C + D) = mass C + mass D := by
  simp [mass, sum_add_distrib]

theorem take_one (h : 0 < mass C) : ∃ x A, C = A + unitAt x := by
  obtain ⟨x, _, h⟩ := sum_pos_iff.mp h
  refine ⟨x, fun i => C i - unitAt x i, ?_⟩
  ext i
  by_cases e : i = x
  · subst i; simp; omega
  simp [unitAt, e]

theorem bulk (c : Common G) (h : 2 * mass D ≤ mass C) : Solves G (twice C) D := by
  induction n : mass D using Nat.strong_induction_on generalizing C D with
  | h n ih =>
    by_cases e : mass D = 0
    · apply Solves.done
      intro x
      rw [sum_eq_zero_iff.mp e x (mem_univ x)]
      exact Nat.zero_le _
    obtain ⟨z, D', a⟩ := take_one (C := D) (by omega)
    obtain ⟨x, C', b⟩ := take_one (C := C) (by omega)
    subst C D
    simp only [mass_add, mass_unit] at h n
    obtain ⟨y, R, r⟩ := take_one (C := C') (by omega)
    subst C'
    simp only [mass_add, mass_unit] at h
    have s := ih (mass D') (by omega) (C := R) (D := D') (by omega) rfl
    rw [twice_add, twice_add, add_assoc]
    exact s.add (two_pairs c y x z)

/-- A threshold guarantees every starting configuration of at least that mass. -/
def Guarantees (G : SimpleGraph V) (D : V → ℕ) (m : ℕ) : Prop :=
  ∀ C : V → ℕ, m ≤ mass C → Solves G C D

def target (G : SimpleGraph V) (D : V → ℕ) := sInf {m | Guarantees G D m}

def single (G : SimpleGraph V) (t : ℕ) := univ.sup fun r => target G (stack r t)

theorem target_le {m : ℕ} (h : Guarantees G D m) : target G D ≤ m :=
  Nat.sInf_le (s := {n | Guarantees G D n}) h

theorem target_spec {m : ℕ} (h : Guarantees G D m) : Guarantees G D (target G D) :=
  Nat.sInf_mem (s := {n | Guarantees G D n}) ⟨m, h⟩

end
end StrongTarget
