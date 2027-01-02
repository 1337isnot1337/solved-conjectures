import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gilbreath prime windows: definitions and the two cited published theorems

Indexing: `nthPrime i = Nat.nth Nat.Prime i`, so `nthPrime 0 = 2`. The written proof uses
`p_1 = 2` and restricts to `i ≥ 2`; here that is `i ≥ 1` (odd primes only).

* `gap i = (p_{i+1} - p_i)/2 - 1` is the normalized odd-prime gap;
* `absDiff f r j` is the depth-`r` entry, with leftmost input `f j`, of the iterated
  absolute-difference triangle of `f`; `arr = absDiff gap` is the array of the written proof.
  The entry `absDiff f r j` has right endpoint `j + r`.
* `SelbergPrimeTupleUpperBound`: the Selberg upper-bound sieve for prime `K`-tuples with
  the singular series (it follows from Green–Tao, Prop. 3.1(i) and Lemma 4.1), stated for partial
  Euler products `∏_{q ≤ z}` with `z ≥ Δ + K`.
* `BFTConsecutivePrimesInTuples`: Theorem 1 of Banks–Freiberg–Turnage-Butterbaugh.
-/

namespace GilbreathPrimeWindowSieve

open Finset

/-- The `(i+1)`-st prime (`nthPrime 0 = 2`). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Normalized prime gap `(p_{i+1} - p_i)/2 - 1`. -/
noncomputable def gap (i : ℕ) : ℤ := ((nthPrime (i + 1) : ℤ) - nthPrime i) / 2 - 1

/-- Iterated absolute differences: `absDiff f 0 j = f j`,
`absDiff f (r+1) j = |absDiff f r (j+1) - absDiff f r j|`. -/
def absDiff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | r + 1, j => |absDiff f r (j + 1) - absDiff f r j|

/-- The normalized odd-prime-gap array `a_i^{(r)}`. -/
noncomputable def arr : ℕ → ℕ → ℤ := absDiff gap

/-- A condition on a window of `k` gaps: the entry of depth `depth` with right endpoint
`endpoint` must lie in a target set, which may depend on the gaps strictly preceding the
right endpoint (the list of the first `endpoint` gaps of the window). -/
structure Cond (k : ℕ) where
  depth : ℕ
  endpoint : ℕ
  depth_le : depth ≤ endpoint
  endpoint_lt : endpoint < k
  target : List ℤ → Finset ℤ

/-- The condition `c` holds for the window whose gaps are `f 0, f 1, …`. -/
def Cond.holds {k : ℕ} (c : Cond k) (f : ℕ → ℤ) : Prop :=
  absDiff f c.depth (c.endpoint - c.depth) ∈
    c.target (List.ofFn fun u : Fin c.endpoint => f u)

open scoped Classical in
/-- `N(X)`: the number of starts `i ≥ 1` (odd primes) with `p_i ≤ X` whose window of gaps
`gap i, gap (i+1), …` satisfies all the conditions `cs`. -/
noncomputable def startCount {k s : ℕ} (cs : Fin s → Cond k) (X : ℝ) : ℕ :=
  ((Icc 1 ⌊X⌋₊).filter fun i =>
    (nthPrime i : ℝ) ≤ X ∧ ∀ j, (cs j).holds fun t => gap (i + t)).card

/-! ### The Selberg upper-bound sieve for prime tuples -/

/-- `ν(q)`: the number of residue classes mod `q` occupied by the offsets. -/
def numResidues {K : ℕ} (b : Fin K → ℕ) (q : ℕ) : ℕ :=
  (univ.image fun j => (b j : ZMod q)).card

/-- The local factor `(1 - ν(q)/q) (1 - 1/q)^{-K}` of the singular series. -/
noncomputable def localFactor {K : ℕ} (b : Fin K → ℕ) (q : ℕ) : ℝ :=
  (1 - (numResidues b q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ K

/-- Partial Euler product of the singular series over primes `q ≤ z`. -/
noncomputable def partialSingularSeries {K : ℕ} (b : Fin K → ℕ) (z : ℕ) : ℝ :=
  ∏ q ∈ Nat.primesLE z, localFactor b q

/-- `Δ`: the product of the positive pairwise differences of the offsets. -/
def pairDiscriminant {K : ℕ} (b : Fin K → ℕ) : ℕ :=
  ∏ ij ∈ (univ : Finset (Fin K × Fin K)).filter (fun ij => ij.1 < ij.2),
    Int.natAbs ((b ij.2 : ℤ) - b ij.1)

/-- **Cited published theorem (Selberg sieve; follows from Green–Tao,
Prop. 3.1(i) and Lemma 4.1).**
For each `K ≥ 1` there are `C, X₀` such that for `X ≥ X₀` and distinct offsets
`b_j ≤ X`, the number of `n` with `√X ≤ n ≤ X` and all `n + b_j` prime is at most
`C 𝔖(b) X / (log X)^K`. The singular series `𝔖(b)` is the limit of the partial products
over `q ≤ z`; for `z ≥ Δ + K` every later local factor lies in `[0, 1]`, so the bound by
`𝔖(b)` is equivalent to the same bound by every such partial product. -/
def SelbergPrimeTupleUpperBound : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ b : Fin K → ℕ, Function.Injective b →
    (∀ j, (b j : ℝ) ≤ X) → ∀ z : ℕ, pairDiscriminant b + K ≤ z →
    (((Icc ⌈√X⌉₊ ⌊X⌋₊).filter fun n => ∀ j, (n + b j).Prime).card : ℝ) ≤
      C * partialSingularSeries b z * X / Real.log X ^ K

/-! ### Banks–Freiberg–Turnage-Butterbaugh, Theorem 1 -/

/-- The tuple of linear forms `x + b_j` is admissible. -/
def Admissible {k : ℕ} (b : Fin k → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ j, ¬ (p : ℤ) ∣ n + b j

/-- A finite set of integers consists of consecutive primes: all its elements are primes and
every prime between two of its elements belongs to it. -/
def ConsecutivePrimes (S : Finset ℤ) : Prop :=
  (∀ x ∈ S, ∃ p : ℕ, p.Prime ∧ x = p) ∧
    ∀ p : ℕ, p.Prime → ∀ x ∈ S, ∀ y ∈ S, x ≤ p → (p : ℤ) ≤ y → (p : ℤ) ∈ S

/-- **Cited published theorem (Banks–Freiberg–Turnage-Butterbaugh, Theorem 1).**
For `m ≥ 2` there is `k_m` such that for every `k ≥ k_m`, all distinct integers
`b_1, …, b_k` with `{x + b_j}` admissible and every positive integer `g` coprime with
`b_1 ⋯ b_k`, some `m` of the `b_j` give, for infinitely many `n ∈ ℕ`, consecutive primes
`g n + b_j`. -/
def BFTConsecutivePrimesInTuples : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ km : ℕ, ∀ k : ℕ, km ≤ k → ∀ b : Fin k → ℤ, Function.Injective b →
    Admissible b → ∀ g : ℕ, 0 < g → Int.gcd g (∏ j, b j) = 1 →
    ∃ S : Finset (Fin k), S.card = m ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ConsecutivePrimes (S.image fun j => (g : ℤ) * n + b j)

/-! ### Basic facts -/

theorem nthPrime_prime (i : ℕ) : (nthPrime i).Prime := Nat.prime_nth_prime i

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem nthPrime_lt_iff {i j : ℕ} : nthPrime i < nthPrime j ↔ i < j :=
  nthPrime_strictMono.lt_iff_lt

theorem nthPrime_le_iff {i j : ℕ} : nthPrime i ≤ nthPrime j ↔ i ≤ j :=
  nthPrime_strictMono.le_iff_le

theorem nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two

theorem count_nthPrime (i : ℕ) : Nat.count Nat.Prime (nthPrime i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

theorem nthPrime_count {q : ℕ} (hq : q.Prime) : nthPrime (Nat.count Nat.Prime q) = q :=
  Nat.nth_count hq

/-- Any prime beyond `p_i` is at least `p_{i+1}`. -/
theorem nthPrime_succ_le {i q : ℕ} (hq : q.Prime) (h : nthPrime i < q) :
    nthPrime (i + 1) ≤ q := by
  have h1 : i < Nat.count Nat.Prime q := by
    have := Nat.count_strict_mono (p := Nat.Prime) (nthPrime_prime i) h
    rwa [count_nthPrime] at this
  rw [← nthPrime_count hq]
  exact nthPrime_le_iff.2 h1

/-- If `q` is the next prime after `p_i`, then `q = p_{i+1}`. -/
theorem nthPrime_succ_eq {i q : ℕ} (hq : q.Prime) (h : nthPrime i < q)
    (hno : ∀ p : ℕ, p.Prime → nthPrime i < p → p < q → False) : nthPrime (i + 1) = q := by
  rcases (nthPrime_succ_le hq h).lt_or_eq with hlt | heq
  · exact (hno _ (nthPrime_prime _) (nthPrime_lt_iff.2 (Nat.lt_add_one i)) hlt).elim
  · exact heq

theorem nthPrime_odd {i : ℕ} (hi : 1 ≤ i) : Odd (nthPrime i) := by
  have h2 : 2 < nthPrime i := by
    rw [← nthPrime_zero]; exact nthPrime_lt_iff.2 hi
  exact (nthPrime_prime i).odd_of_ne_two (by omega)

/-- For `i ≥ 1`, the raw gap equals `2 (gap i + 1)` and `gap i ≥ 0`. -/
theorem gap_spec {i : ℕ} (hi : 1 ≤ i) :
    (nthPrime (i + 1) : ℤ) - nthPrime i = 2 * (gap i + 1) ∧ 0 ≤ gap i := by
  obtain ⟨a, ha⟩ := nthPrime_odd hi
  obtain ⟨b, hb⟩ := nthPrime_odd (show 1 ≤ i + 1 by omega)
  have hlt := nthPrime_lt_iff.2 (Nat.lt_add_one i)
  have hd : (nthPrime (i + 1) : ℤ) - nthPrime i = 2 * ((b : ℤ) - a) := by
    rw [ha, hb]; push_cast; ring
  have hba : a < b := by omega
  unfold gap
  rw [hd, Int.mul_ediv_cancel_left _ (by norm_num)]
  constructor
  · ring
  · omega

/-- Shifting the input shifts the triangle. -/
theorem absDiff_shift (f : ℕ → ℤ) (i : ℕ) :
    ∀ r j, absDiff (fun t => f (i + t)) r j = absDiff f r (i + j) := by
  intro r
  induction r with
  | zero => intro j; rfl
  | succ r ih => intro j; simp only [absDiff, ih, Nat.add_assoc]

/-- The entry `absDiff f r j` depends only on `f` on `[j, j + r]`. -/
theorem absDiff_congr {f g : ℕ → ℤ} :
    ∀ r j, (∀ t, j ≤ t → t ≤ j + r → f t = g t) → absDiff f r j = absDiff g r j := by
  intro r
  induction r with
  | zero => intro j h; exact h j le_rfl (by omega)
  | succ r ih =>
    intro j h
    simp only [absDiff]
    rw [ih (j + 1) (fun t h1 h2 => h t (by omega) (by omega)),
      ih j (fun t h1 h2 => h t h1 (by omega))]

/-- The condition for the actual window at start `i` in terms of the array `arr`. -/
theorem Cond.holds_iff {k : ℕ} (c : Cond k) (i : ℕ) :
    c.holds (fun t => gap (i + t)) ↔
      arr c.depth (i + (c.endpoint - c.depth)) ∈
        c.target (List.ofFn fun u : Fin c.endpoint => gap (i + u)) := by
  unfold Cond.holds arr
  rw [absDiff_shift]

end GilbreathPrimeWindowSieve
