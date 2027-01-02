import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Random residues: an averaging lemma

For a finite set `P` of positive integers and `y ∈ ℕ` there is a choice of one class `r p` for
every `p ∈ P` such that at most `y ∏_{p ∈ P} (1 - 1/p)` integers of `[1,y]` avoid all the
chosen classes.  This is the expectation computation of the written proof, done by averaging
over all `∏ p` choices of classes: for each `n`, exactly `∏ (p - 1)` choices avoid `n`.
-/

namespace Erdos467TwoPrimeCovers

open Finset

/-- `a < p` and `n ≡ a (mod p)` force `a = n mod p`. -/
theorem modEq_iff_eq_emod {n : ℤ} {p a : ℕ} (hp : 0 < p) (ha : a < p) :
    n ≡ (a : ℤ) [ZMOD p] ↔ a = (n % p).toNat := by
  have h0 : (0 : ℤ) ≤ n % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : n % p < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  constructor
  · intro h
    have : n % p = (a : ℤ) % p := h
    rw [Int.emod_eq_of_lt (a := (a : ℤ)) (by positivity) (by exact_mod_cast ha)] at this
    omega
  · intro h
    show n % p = (a : ℤ) % p
    rw [Int.emod_eq_of_lt (a := (a : ℤ)) (by positivity) (by exact_mod_cast ha)]
    omega

/-- **Averaging over residues.** -/
theorem exists_res_avoid_le (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (y : ℕ) :
    ∃ r : ℕ → ℤ,
      ((((Icc 1 y).filter (fun n : ℕ => ∀ p ∈ P, ¬ (n : ℤ) ≡ r p [ZMOD p])).card : ℝ) ≤
        y * ∏ p ∈ P, (1 - 1 / (p : ℝ))) := by
  classical
  set ι := {p // p ∈ P}
  let Ω : Finset (ι → ℕ) := Fintype.piFinset (fun i : ι => range i.1)
  let avoid : (ι → ℕ) → ℕ → Prop := fun ω n => ∀ i : ι, ω i ≠ ((n : ℤ) % i.1).toNat
  let cnt : (ι → ℕ) → ℕ := fun ω => ((Icc 1 y).filter (fun n => avoid ω n)).card
  -- number of choices avoiding a fixed `n`
  have hfib : ∀ n : ℕ, (Ω.filter (fun ω => avoid ω n)).card = ∏ i : ι, (i.1 - 1) := by
    intro n
    have e : Ω.filter (fun ω => avoid ω n) =
        Fintype.piFinset (fun i : ι => (range i.1).erase ((n : ℤ) % i.1).toNat) := by
      ext ω
      simp only [Ω, avoid, mem_filter, Fintype.mem_piFinset, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩ i; exact ⟨h2 i, h1 i⟩
      · intro h; exact ⟨fun i => (h i).2, fun i => (h i).1⟩
    rw [e, Fintype.card_piFinset]
    refine prod_congr rfl fun i _ => ?_
    have hp := hP i.1 i.2
    rw [card_erase_of_mem, card_range]
    rw [mem_range]
    have h0 : (0 : ℤ) ≤ (n : ℤ) % i.1 := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have h1 : (n : ℤ) % i.1 < i.1 := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    omega
  have hΩ : Ω.card = ∏ i : ι, i.1 := by
    rw [Fintype.card_piFinset]; simp
  have hsum : ∑ ω ∈ Ω, cnt ω = y * ∏ i : ι, (i.1 - 1) := by
    simp only [cnt, card_filter]
    rw [sum_comm]
    rw [sum_congr rfl (fun n _ => (card_filter (fun ω => avoid ω n) Ω).symm)]
    simp only [hfib, sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
  have hne : Ω.Nonempty := ⟨fun _ => 0, by
    simp only [Ω, Fintype.mem_piFinset, mem_range]; intro i; exact hP i.1 i.2⟩
  obtain ⟨ω, hω, hle⟩ := exists_le_of_sum_le (s := Ω) (f := fun ω => cnt ω * ∏ i : ι, i.1)
    (g := fun _ => y * ∏ i : ι, (i.1 - 1)) hne (by
      rw [← sum_mul, hsum, sum_const, hΩ, smul_eq_mul, mul_comm])
  have hωr : ∀ i : ι, ω i < i.1 := by
    intro i
    have := Fintype.mem_piFinset.1 hω i
    exact mem_range.1 this
  refine ⟨fun p => if h : p ∈ P then (ω ⟨p, h⟩ : ℤ) else 0, ?_⟩
  have hset : (Icc 1 y).filter (fun n : ℕ => ∀ p ∈ P,
      ¬ (n : ℤ) ≡ (if h : p ∈ P then (ω ⟨p, h⟩ : ℤ) else 0) [ZMOD p]) =
      (Icc 1 y).filter (fun n => avoid ω n) := by
    refine filter_congr fun n _ => ?_
    simp only [avoid]
    constructor
    · intro h i hi
      have := h i.1 i.2
      simp only [i.2, ↓reduceDIte] at this
      exact this ((modEq_iff_eq_emod (hP i.1 i.2) (hωr i)).2 hi)
    · intro h p hp
      simp only [hp, ↓reduceDIte]
      intro hm
      exact h ⟨p, hp⟩ ((modEq_iff_eq_emod (hP p hp) (hωr ⟨p, hp⟩)).1 hm)
  rw [hset]
  have hprod_pos : (0 : ℝ) < ∏ i : ι, (i.1 : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast hP i.1 i.2
  have hle' : (cnt ω : ℝ) * ∏ i : ι, (i.1 : ℝ) ≤ y * ∏ i : ι, ((i.1 : ℝ) - 1) := by
    have := hle
    have h2 : ((cnt ω * ∏ i : ι, i.1 : ℕ) : ℝ) ≤ ((y * ∏ i : ι, (i.1 - 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2
    rw [prod_congr rfl (fun i _ => Nat.cast_sub (hP i.1 i.2))] at h2
    simpa using h2
  have e : ∏ p ∈ P, (1 - 1 / (p : ℝ)) = (∏ i : ι, ((i.1 : ℝ) - 1)) / ∏ i : ι, (i.1 : ℝ) := by
    rw [← prod_div_distrib, ← prod_coe_sort P]
    refine prod_congr rfl fun i _ => ?_
    have : (0 : ℝ) < i.1 := by exact_mod_cast hP i.1 i.2
    field_simp
  rw [e, mul_div_assoc']
  rw [le_div_iff₀ hprod_pos]
  exact hle'

end Erdos467TwoPrimeCovers
