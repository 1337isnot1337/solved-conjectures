-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Construction.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularTransfer



open Finset BigOperators

namespace VincularIntegrality

theorem Core.eq_of_starts {n : Nat} {a b : Core n} (h : a.starts = b.starts) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem Core.minLength {n : Nat} (c : Core n) : 26 ≤ n := by
  have := c.space0
  have := c.space1
  have := c.space2
  have := c.last
  omega

def Core.canonical : Core 26 where
  starts i := ⟨7 * i.val, by omega⟩
  space0 := by decide
  space1 := by decide
  space2 := by decide
  last := by decide

theorem Core.canonical_unique (c : Core 26) : c = Core.canonical := by
  have h0 := c.space0
  have h1 := c.space1
  have h2 := c.space2
  have h3 := c.last
  apply Core.eq_of_starts
  funext i
  apply Fin.ext
  fin_cases i
  · change (c.starts 0).val = 0; omega
  · change (c.starts 1).val = 7; omega
  · change (c.starts 2).val = 14; omega
  · change (c.starts 3).val = 21; omega

theorem Core.startBound {n : Nat} (c : Core n) (g : Fin 4) :
    (c.starts g).val + (if g.val = 3 then 5 else 6) ≤ n := by
  have h0 := c.space0
  have h1 := c.space1
  have h2 := c.space2
  have h3 := c.last
  fin_cases g
  · change (c.starts 0).val + 6 ≤ n; omega
  · change (c.starts 1).val + 6 ≤ n; omega
  · change (c.starts 2).val + 6 ≤ n; omega
  · exact h3

def coreAt {n : Nat} (c : Core n) (i : Fin 23) : Fin n :=
  ⟨(c.starts ⟨i.val / 6, by omega⟩).val + i.val % 6, by
    have h := c.startBound ⟨i.val / 6, by omega⟩
    dsimp only at h
    split at h <;> omega⟩

def coreReference (i : Fin 23) : Nat :=
  if i.val / 6 < 3 ∧ i.val % 6 = 4 then 21 + i.val / 6
  else 20 - (i.val - min 3 (i.val / 6) - (if i.val / 6 < 3 ∧ i.val % 6 = 5 then 1 else 0))

def coreOrder {n : Nat} (word : Fin n → Nat) (c : Core n) : Prop :=
  ∀ i j : Fin 23, (word (coreAt c i) < word (coreAt c j)) ↔ (coreReference i < coreReference j)

instance {n : Nat} (word : Fin n → Nat) (c : Core n) : Decidable (coreOrder word c) := by
  unfold coreOrder
  infer_instance

def observedBit (a threshold : Nat) : Nat := if threshold < a then 1 else 0

def coreBits {n : Nat} (word : Fin n → Nat) (c : Core n) (i : Fin 6) : Nat :=
  let g : Fin 3 := ⟨i.val / 2, by omega⟩
  observedBit (word (if i.val % 2 = 0 then leftFiller c g else rightFiller c g))
    (word (threshold c g))

theorem coreBits_le_one {n : Nat} (word : Fin n → Nat) (c : Core n) (i : Fin 6) :
    coreBits word c i ≤ 1 := by
  unfold coreBits observedBit
  dsimp only
  split <;> split <;> decide

def encodeBits (f : Fin 6 → Nat) : Nat :=
  32 * f 0 + 16 * f 1 + 8 * f 2 + 4 * f 3 + 2 * f 4 + f 5

def coreWorld {n : Nat} (word : Fin n → Nat) (c : Core n) : Fin 64 :=
  ⟨encodeBits (coreBits word c), by
    have h := coreBits_le_one word c
    unfold encodeBits
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    have := h 4
    have := h 5
    omega⟩

noncomputable def statistic (n : Nat) (word : Fin n → Nat) : Nat := by
  classical
  exact ∑ c : Core n, if coreOrder word c then target (coreWorld word c) else 0

theorem statistic_zero_of_lt {n : Nat} (word : Fin n → Nat) (hlt : n < 26) :
    statistic n word = 0 := by
  classical
  unfold statistic
  apply Finset.sum_eq_zero
  intro c _
  exact (Nat.not_le_of_lt hlt c.minLength).elim

theorem statistic_pos_core {n : Nat} {word : Fin n → Nat} (hp : 0 < statistic n word) :
    ∃ c : Core n, coreOrder word c := by
  classical
  by_contra h
  push Not at h
  unfold statistic at hp
  simp [h] at hp

/-- The upper growth bound holds on every permutation, hence also for the mean. -/
theorem statistic_quartic_bound (n : Nat) (word : Fin n → Nat) :
    statistic n word ≤ 2 * (n+1)^4 := by
  classical
  have ht : ∀ w : Fin 64, target w ≤ 2 := by decide
  have hc : Fintype.card (Core n) ≤ (n+1)^4 := by
    have hi : Function.Injective (Core.starts (n := n)) := by
      intro a b h
      exact Core.eq_of_starts h
    simpa using Fintype.card_le_of_injective _ hi
  calc
    statistic n word ≤ ∑ _ : Core n, (2 : Nat) := by
      unfold statistic
      apply Finset.sum_le_sum
      intro c _
      split
      · exact ht _
      · omega
    _ = 2 * Fintype.card (Core n) := by simp [Nat.mul_comm]
    _ ≤ 2 * (n+1)^4 := Nat.mul_le_mul_left 2 hc

end VincularIntegrality
