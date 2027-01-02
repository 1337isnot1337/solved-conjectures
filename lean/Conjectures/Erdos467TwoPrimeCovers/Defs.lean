import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 467: two-colour prime covers, definitions

A *system* colours every natural number red (`true`) or blue (`false`) and picks one residue
class `res p` for it; only primes are used.  An integer `n` is *hit in colour `c`* by a finite
set `A` of primes if `n ≡ res p (mod p)` for some `p ∈ A` of colour `c`.

* `CoverableBoth x y`: the primes up to `x` admit a colouring and one class per prime so that
  every integer of `[1,y]` is hit in both colours.
* `H x`: the largest such `y` (`sSup`; the set is bounded, see `SmoothSplit.lean`).
* `missCount S N X`: the number of pairs `(n, c)` with `1 ≤ n ≤ X` and no hit of colour `c`
  at `n` by the primes up to `N`.  An integer can contribute twice.
-/

namespace Erdos467TwoPrimeCovers

open Finset

/-- A colouring (`true` is red, `false` is blue) and one residue class for every prime. -/
structure System where
  /-- The colour of each prime. -/
  colour : ℕ → Bool
  /-- The chosen residue class of each prime. -/
  res : ℕ → ℤ

/-- `n` is hit in colour `c` by the primes of `A`. -/
def HitIn (S : System) (A : Finset ℕ) (c : Bool) (n : ℤ) : Prop :=
  ∃ p ∈ A, S.colour p = c ∧ n ≡ S.res p [ZMOD p]

/-- Every integer of `[1,y]` is hit in both colours by the primes of `A`. -/
def DoubleCoverIn (S : System) (A : Finset ℕ) (y : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ y → ∀ c : Bool, HitIn S A c n

/-- The primes up to `x` admit a red–blue partition and one class per prime covering every
integer of `[1,y]` in both colours. -/
def CoverableBoth (x y : ℕ) : Prop := ∃ S : System, DoubleCoverIn S (Nat.primesLE x) y

/-- `H(x)`: the largest `y` with `CoverableBoth x y`. -/
noncomputable def H (x : ℕ) : ℕ := sSup {y : ℕ | CoverableBoth x y}

/-- Erdős problem 467 on the convention `1 ≤ n < x`: for every sufficiently large `x` the primes
up to `x` admit a partition and classes covering every `1 ≤ n < x` in both colours.  It is open
(see `erdos467_iff_H`).  The convention `0 ≤ n < x` of Formal Conjectures is `Erdos467Zero`,
which implies this one. -/
def Erdos467 : Prop := ∀ᶠ x : ℕ in Filter.atTop, CoverableBoth x (x - 1)

/-- Erdős problem 467 on the convention `0 ≤ n < x`, after translation by one: `x` integers. -/
def Erdos467Zero : Prop := ∀ᶠ x : ℕ in Filter.atTop, CoverableBoth x x

theorem CoverableBoth.mono {x y y' : ℕ} (h : CoverableBoth x y) (hy : y' ≤ y) : CoverableBoth x y' := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun n h1 h2 c => hS n h1 (h2.trans hy) c⟩

theorem erdos467_of_zero (h : Erdos467Zero) : Erdos467 :=
  h.mono fun x hx => hx.mono (Nat.sub_le x 1)

/-- The integers of `[1,X]` missed in colour `c` by the primes of `A`. -/
noncomputable def missSet (S : System) (A : Finset ℕ) (c : Bool) (X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (fun n => ¬ HitIn S A c n)

/-- The number of missed colour hits on `[1,X]` using the primes of `A`. -/
noncomputable def missIn (S : System) (A : Finset ℕ) (X : ℕ) : ℕ :=
  (missSet S A true X).card + (missSet S A false X).card

/-- The number of missed colour hits on `[1,X]` using the primes up to `N`. -/
noncomputable def missCount (S : System) (N X : ℕ) : ℕ := missIn S (Nat.primesLE N) X

theorem mem_missSet {S : System} {A : Finset ℕ} {c : Bool} {X n : ℕ} :
    n ∈ missSet S A c X ↔ (1 ≤ n ∧ n ≤ X) ∧ ¬ HitIn S A c n := by
  classical
  unfold missSet; simp [mem_filter, mem_Icc]

theorem HitIn.mono {S : System} {A B : Finset ℕ} (h : A ⊆ B) {c : Bool} {n : ℤ}
    (hn : HitIn S A c n) : HitIn S B c n := by
  obtain ⟨p, hp, h1, h2⟩ := hn
  exact ⟨p, h hp, h1, h2⟩

/-- A system with no misses on `[1,y]` is a double cover. -/
theorem doubleCover_of_missIn_eq_zero {S : System} {A : Finset ℕ} {y : ℕ}
    (h : missIn S A y = 0) : DoubleCoverIn S A y := by
  intro n h1 h2 c
  by_contra hc
  have hmem : n ∈ missSet S A c y := mem_missSet.2 ⟨⟨h1, h2⟩, hc⟩
  unfold missIn at h
  cases c
  · have : (missSet S A false y).card ≠ 0 := Finset.card_ne_zero.2 ⟨n, hmem⟩
    omega
  · have : (missSet S A true y).card ≠ 0 := Finset.card_ne_zero.2 ⟨n, hmem⟩
    omega

/-- Strict endpoints: discarding one point saves at most two misses. -/
theorem missIn_le_pred_add_two (S : System) (A : Finset ℕ) (X : ℕ) :
    missIn S A X ≤ missIn S A (X - 1) + 2 := by
  have key : ∀ c, (missSet S A c X).card ≤ (missSet S A c (X - 1)).card + 1 := by
    intro c
    have hsub : missSet S A c X ⊆ insert X (missSet S A c (X - 1)) := by
      intro n hn
      rw [mem_missSet] at hn
      rw [mem_insert, mem_missSet]
      by_cases hX : n = X
      · exact Or.inl hX
      · exact Or.inr ⟨⟨hn.1.1, by omega⟩, hn.2⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  unfold missIn
  have := key true; have := key false
  omega

end Erdos467TwoPrimeCovers
