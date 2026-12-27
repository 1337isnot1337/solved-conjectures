import GrekosGuardIntervals
import GrekosVerify
import Mathlib.Order.Interval.Finset.Nat

/-!
# Signed candidate equations for decoded words

Separate the k versioned occurrences from the n slots whose intervals
are known without a word. A word determines an interval at each digit
through its header and full contents. Distinct occurrences, including
those with identical headers, make independent choices.
-/

namespace GrekosCompose

open GrekosVerify

/-- One candidate, after incorporating the low correction and the signed
tops. The upper case uses T = 0. The header is the complete class label. -/
structure Model (ι : Type*) (k n : ℕ) where
  H : Finset ι
  header : Fin k → H → Bool
  checks : ℕ
  inspect : Fin checks → Finset ι
  accept : (a : Fin checks) → (H → Bool) → (inspect a → Bool) → Prop
  slot : ℕ → (H → Bool) → (ι → Bool) → ℤ × ℤ
  known : ℕ → Fin n → ℤ × ℤ
  probes : ℕ
  look : ℕ → Fin k → Fin probes → Finset ι
  query : (j : ℕ) → (r : Fin k) → (q : Fin probes) → (look j r q → Bool) → ℤ × ℤ
  h : ℕ
  Q : ℤ
  L : ℕ
  e : ℕ → ℤ
  a : ℤ
  T : ℤ
  reset : ℕ → Prop
  width : ℕ

/-- The complete family of short windows, including empty ones. -/
structure Span (L w : ℕ) where
  i : ℕ
  stop : ℕ
  ordered : i ≤ stop
  within : stop ≤ L
  short : stop ≤ i+w+1

variable {ι : Type*} {k n : ℕ} (D : Model ι k n)

/-- A genuine word at the specified occurrence passes every local check. -/
def Good (r : Fin k) (v : ι → Bool) : Prop :=
  bits D.H v = D.header r ∧
    ∀ a, D.accept a (D.header r) (bits (D.inspect a) v)

/-- Each digit has one closed interval for every occurrence. -/
def row (x : Fin k → ι → Bool) (j : ℕ) : Fin (k+n) → ℤ × ℤ :=
  Fin.append (fun r => D.slot j (D.header r) (x r)) (D.known j)

/-- Direct existence of digits solving the signed equation, without
any condition on the readings. -/
def Equation (x : Fin k → ι → Bool) : Prop :=
  ∃ d : ℕ → Fin (k+n) → ℤ,
    (∀ j < D.L, ∀ r, d j r ∈ Set.Icc (row D x j r).1 (row D x j r).2) ∧
    (∑ j ∈ Finset.range D.L, ((∑ r, d j r) - D.e j) * D.Q^j) ≡
      D.a * D.Q^D.L [ZMOD D.T * D.Q^D.L]

/-- A single assignment of genuine words and independent legal digits. -/
def Solution : Prop :=
  ∃ x : Fin k → ι → Bool, (∀ r, Good D r (x r)) ∧ Equation D x

/-- Sum the interval endpoints of the given slots. -/
def aggregate {p : ℕ} (A : ℕ → Fin p → ℤ × ℤ) : ℕ → Set ℤ :=
  GrekosGuard.totals (fun j r => (A j r).1) (fun j r => (A j r).2)

/-- A short test on a specified family of intervals. -/
def feasible (s : Span D.L D.width) (A : ℕ → Fin (k+n) → ℤ × ℤ) : Prop :=
  GrekosGuard.Window D.Q (100*D.h) (aggregate A) D.e (fun u => u ≡ D.a [ZMOD D.T])
    D.L s.i s.stop

def InRange (j : ℕ) (z : ℤ × ℤ) : Prop :=
  -(2*D.Q) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 2*D.Q ∧ (D.reset j → z.1 = z.2)

/-- The elementary digit and spacing hypotheses for this candidate.
An invalid full word need not describe a legal digit interval. -/
structure Bounds : Prop where
  few : k+n+1 ≤ D.h
  large : 200*(D.h : ℤ) < D.Q
  target : ∀ j < D.L, |D.e j| ≤ 2*D.Q
  live : ∀ j < D.L, ∀ r v, Good D r v → InRange D j (D.slot j (D.header r) v)
  known : ∀ j < D.L, ∀ r, InRange D j (D.known j r)
  often : ∀ i, i + D.width ≤ D.L → ∃ j, i ≤ j ∧ j < i + D.width ∧ D.reset j

variable {D} {x : Fin k → ι → Bool}

/-- The slot-level bounds give the precise local criterion including
the terminal congruence. -/
theorem equation_iff (bd : Bounds D) (good : ∀ r, Good D r (x r)) :
    Equation D x ↔ ∀ s, feasible D s (row D x) := by
  have range (j : ℕ) (hj : j < D.L) (r : Fin (k+n)) : InRange D j (row D x j r) := by
    cases r using Fin.addCases with
    | left r =>
      rw [row, Fin.append_left]
      exact bd.live j hj r _ (good r)
    | right r =>
      rw [row, Fin.append_right]
      exact bd.known j hj r
  have test := GrekosGuard.candidate_iff (a := D.a) (T := D.T)
    (lo := fun j r => (row D x j r).1) (hi := fun j r => (row D x j r).2)
    bd.few bd.large (fun j hj r => (range j hj r).2.1)
    (fun j hj r => ⟨(range j hj r).1, (range j hj r).2.2.1⟩) bd.target
    (fun j hj h r => (range j hj r).2.2.2 h) bd.often
  exact test.trans ⟨fun all s => all _ _ s.ordered s.within s.short,
    fun all i stop hk le short => all ⟨i, stop, hk, le, short⟩⟩

/-- A header-preserving reassignment keeps both endpoint sums fixed
at every place, even when the individual intervals move. -/
theorem aggregate_perm (D : Model ι k n) (x : Fin k → ι → Bool)
    (σ : Equiv.Perm (Fin k)) (same : D.header ∘ σ = D.header) :
    aggregate (row D (x ∘ σ)) = aggregate (row D x) := by
  have hdr (r : Fin k) : D.header (σ r) = D.header r := congrFun same r
  have sums (j : ℕ) (f : ℤ × ℤ → ℤ) :
      (∑ r, f (row D (x ∘ σ) j r)) = ∑ r, f (row D x j r) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add (fun r => f (row D x j r))]
    simp only [row, Fin.append_left, Fin.append_right, Function.comp_apply]
    exact congrArg (· + ∑ r, f (D.known j r)) (by
      simpa only [hdr] using Equiv.sum_comp σ (fun r => f (D.slot j (D.header r) (x r))))
  funext j
  unfold aggregate GrekosGuard.totals
  rw [sums j Prod.fst, sums j Prod.snd]

end GrekosCompose
