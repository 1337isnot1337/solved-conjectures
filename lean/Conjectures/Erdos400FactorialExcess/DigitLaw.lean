import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős #400: the suffix-comparison digit law (`two-factors/entropy.md`)

Words are lists of base-`p` digits, most significant first.  The state recursion
`s_{N+1} = 0`, `s_i = [x_i + s_{i+1} > d_i]` of `entropy.md` detects exactly whether the suffix
of `x` starting at `i` is strictly greater than the corresponding suffix of `d`
(`state_eq_one_iff`); a strict comparison survives any appended digits (`lt_append`); and for an
incoming state `b` exactly `p - 1 - d_i + b` digits give state one (`card_state_one`).
-/

namespace Erdos400FactorialExcess

/-- The value of a digit word, most significant digit first. -/
def wordVal (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * p ^ xs.length + wordVal p xs

/-- The carry state recursion `s_i = [x_i + s_{i+1} > d_i]`, `s_{N+1} = 0`. -/
def state : List ℕ → List ℕ → ℕ
  | x :: xs, d :: ds => if d < x + state xs ds then 1 else 0
  | _, _ => 0

theorem state_le_one : ∀ xs ds : List ℕ, state xs ds ≤ 1
  | _ :: _, _ :: _ => by simp only [state]; split_ifs <;> omega
  | [], _ => by simp [state]
  | _ :: _, [] => by simp [state]

theorem wordVal_lt {p : ℕ} : ∀ xs : List ℕ, (∀ x ∈ xs, x < p) → wordVal p xs < p ^ xs.length
  | [], _ => by simp [wordVal]
  | x :: xs, h => by
    have hx : x < p := h x (by simp)
    have ih := wordVal_lt xs fun y hy => h y (by simp [hy])
    simp only [wordVal, List.length_cons, pow_succ]
    have : x * p ^ xs.length + wordVal p xs < (x + 1) * p ^ xs.length := by nlinarith
    calc x * p ^ xs.length + wordVal p xs < (x + 1) * p ^ xs.length := this
      _ ≤ p * p ^ xs.length := Nat.mul_le_mul_right _ hx
      _ = p ^ xs.length * p := by ring

/-- **The state detects the strict suffix comparison** (`entropy.md`, the digit law). -/
theorem state_eq_one_iff {p : ℕ} : ∀ (xs ds : List ℕ), xs.length = ds.length →
    (∀ x ∈ xs, x < p) → (∀ d ∈ ds, d < p) →
    (state xs ds = 1 ↔ wordVal p ds < wordVal p xs)
  | [], [], _, _, _ => by simp [state, wordVal]
  | x :: xs, d :: ds, hl, hx, hd => by
    have hl' : xs.length = ds.length := by simpa using hl
    have ih := state_eq_one_iff xs ds hl' (fun y hy => hx y (by simp [hy]))
      (fun y hy => hd y (by simp [hy]))
    have bx := wordVal_lt (p := p) xs (fun y hy => hx y (by simp [hy]))
    have bd := wordVal_lt (p := p) ds (fun y hy => hd y (by simp [hy]))
    rw [← hl'] at bd
    simp only [state, wordVal, hl']
    rw [← hl'] at *
    have h1 := state_le_one xs ds
    set P := p ^ xs.length
    constructor
    · intro h
      split_ifs at h with hlt
      · rcases Nat.lt_or_ge d x with hdx | hdx
        · have : (d + 1) * P ≤ x * P := Nat.mul_le_mul_right _ hdx
          nlinarith
        · have hs : state xs ds = 1 := by omega
          have hdx' : d = x := by omega
          subst hdx'
          have := (ih.1 hs)
          omega
    · intro h
      split_ifs with hif
      · rfl
      exfalso
      apply hif
      rcases Nat.lt_or_ge d x with hdx | hdx
      · omega
      · rcases Nat.lt_or_ge x d with hxd | hxd
        · have : (x + 1) * P ≤ d * P := Nat.mul_le_mul_right _ hxd
          nlinarith
        · have hdx' : d = x := by omega
          subst hdx'
          have := ih.2 (by omega)
          omega
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- **A strict comparison survives all following digits.** -/
theorem lt_append {p : ℕ} (xs ds ys es : List ℕ)
    (hle : ys.length = es.length) (he : ∀ e ∈ es, e < p)
    (h : wordVal p ds < wordVal p xs) :
    wordVal p (ds ++ es) < wordVal p (xs ++ ys) := by
  have val_append : ∀ (us vs : List ℕ), wordVal p (us ++ vs) =
      wordVal p us * p ^ vs.length + wordVal p vs := by
    intro us vs
    induction us with
    | nil => simp [wordVal]
    | cons u us ih => simp only [List.cons_append, wordVal, List.length_append, ih, pow_add]; ring
  rw [val_append, val_append, hle]
  have be := wordVal_lt es he
  have : (wordVal p ds + 1) * p ^ es.length ≤ wordVal p xs * p ^ es.length :=
    Nat.mul_le_mul_right _ h
  nlinarith

/-- **Digit count** (`entropy.md`): for a target digit `a < p` and incoming state `b ≤ 1`,
exactly `p - 1 - a + b` digits `x < p` give state one. -/
theorem card_state_one {p a b : ℕ} (ha : a < p) (hb : b ≤ 1) :
    ((Finset.range p).filter (fun x => a < x + b)).card = p - 1 - a + b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · have : (Finset.range p).filter (fun x => a < x + 0) = Finset.Ioo a p := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]; omega
    rw [this, Nat.card_Ioo]; omega
  · have : (Finset.range p).filter (fun x => a < x + 1) = Finset.Ico a p := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega

end Erdos400FactorialExcess
