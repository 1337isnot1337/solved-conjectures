import WildFourDefs

/-!
# Costs of consecutive repairs

Each move from a common layout repairs its only failed colour. Its cost is
the number of colours that fail afterwards. The numerical estimates for
finding a layout are external to these lemmas.
-/

namespace WildExchange
open Finset

variable {M C : Type*} [DecidableEq C]

/-- Sum of costs of the moves in R. -/
def total (R : Finset M) (fail : M → Finset C) : ℕ := ∑ s ∈ R, (fail s).card

def cheap (R : Finset M) (fail : M → Finset C) : Finset M :=
  R.filter fun s => (fail s).card = 1

def hit (R : Finset M) (fail : M → Finset C) (d : C) : Finset M :=
  R.filter fun s => d ∈ fail s

def keep (R : Finset M) (fail : M → Finset C) (d : C) (n : ℕ) : Finset M :=
  R.filter fun s => d ∉ fail s ∧ (fail s).card ≤ n

/-- The two bounds needed at one and the same layout. -/
structure Budget (R : Finset M) (fail : M → Finset C) (a b : ℕ) : Prop where
  single : total R fail + a ≤ 2 * R.card
  guarded : ∀ d, total R fail + 2 * (hit R fail d).card + b ≤ 3 * R.card

variable {R : Finset M} {fail : M → Finset C} {a b : ℕ}

omit [DecidableEq C] in
theorem cheap_bound (positive : ∀ s ∈ R, 0 < (fail s).card) :
    2 * R.card ≤ total R fail + (cheap R fail).card := by
  have hsum : ∑ _s ∈ R, 2 ≤
      ∑ s ∈ R, ((fail s).card + if (fail s).card = 1 then 1 else 0) := by
    refine sum_le_sum fun s hs => ?_
    have := positive s hs
    split <;> omega
  rw [sum_add_distrib, ← total, ← sum_filter] at hsum
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hsum
  unfold cheap
  omega

theorem Budget.many (h : Budget R fail a b) (positive : ∀ s ∈ R, 0 < (fail s).card) :
    a ≤ (cheap R fail).card := by
  have := cheap_bound positive
  have := h.single
  omega

/-- A protected move of cost one earns two units, one of cost two earns one.
Even a move hitting the protected colour earns at least one unit of cost. -/
theorem saving (positive : ∀ s ∈ R, 0 < (fail s).card) (d : C)
    (hd : total R fail + 2 * (hit R fail d).card + b ≤ 3 * R.card) :
    b ≤ (keep R fail d 1).card + (keep R fail d 2).card := by
  have hs : ∑ _s ∈ R, 3 ≤ ∑ s ∈ R, ((fail s).card +
      (if d ∈ fail s then 2 else 0) +
      (if d ∉ fail s ∧ (fail s).card ≤ 1 then 1 else 0) +
      (if d ∉ fail s ∧ (fail s).card ≤ 2 then 1 else 0)) := by
    refine sum_le_sum fun s hs => ?_
    have := positive s hs
    by_cases hd : d ∈ fail s
    · simp only [hd, not_true_eq_false, false_and, ite_false, ite_true]
      omega
    · simp only [hd, not_false_eq_true, true_and, ite_false]
      split <;> split <;> omega
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one] at hs
  unfold total hit at hd
  unfold keep
  omega

theorem Budget.kept (h : Budget R fail a b) (positive : ∀ s ∈ R, 0 < (fail s).card)
    (d : C) : b ≤ (keep R fail d 1).card + (keep R fail d 2).card :=
  saving positive d (h.guarded d)

theorem keep_mono (R : Finset M) (fail : M → Finset C) (d : C) :
    keep R fail d 1 ⊆ keep R fail d 2 := by
  intro t ht
  obtain ⟨hR, hd, hn⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hR, hd, hn.trans (by decide)⟩

theorem Budget.continuations (h : Budget R fail a b)
    (positive : ∀ s ∈ R, 0 < (fail s).card) (d : C) :
    b ≤ 2 * (keep R fail d 2).card := by
  have := h.kept positive d
  have := card_le_card (keep_mono R fail d)
  omega

/-- Apply the old score in units of 1/72, with the two new corrections.
D can count hits on a larger set of moves than R. -/
theorem of_score [Fintype C] (D : C → ℕ) (σ score u q x b : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (base : σ + 72 * total R fail + 72 * b +
      144 * (∑ d, (D d - u)) ≤ score + 144 * R.card)
    (small : score + 72 * q < σ) (correction : x + 2 * u ≤ R.card + b) :
    Budget R fail (q + 1) (x + q + 1) := by
  constructor
  · omega
  · intro d
    have h := caps d
    have ht : D d - u ≤ ∑ e, (D e - u) :=
      single_le_sum (f := fun e => D e - u) (fun _ _ => Nat.zero_le _) (mem_univ d)
    omega

/-- The analogous calculation for one or two copies of a single protected colour. -/
theorem protected_score [Fintype C] (D : C → ℕ) (σ score u w : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d)
    (base : σ + 72 * w * u + 72 * total R fail +
      72 * w * (∑ d, (D d - u)) ≤ score + 144 * R.card)
    (positive : ∀ s ∈ R, 0 < (fail s).card) (d : C) :
    σ + 72 * w * (hit R fail d).card ≤ score + 72 * (cheap R fail).card := by
  have ht : D d - u ≤ ∑ e, (D e - u) :=
    single_le_sum (f := fun e => D e - u) (fun _ _ => Nat.zero_le _) (mem_univ d)
  have h := caps d
  have hl : (hit R fail d).card ≤ u + ∑ e, (D e - u) := by omega
  have hm := Nat.mul_le_mul_left (72 * w) hl
  rw [Nat.mul_add] at hm
  have := cheap_bound positive
  omega

end WildExchange
