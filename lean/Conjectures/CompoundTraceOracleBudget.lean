import Conjectures.CompoundTraceRandomTape

/-! Polynomial resource bounds for the finite random-tape reduction.
The table sizes count indexed data and comparisons. They do not measure
the running time of Lean's evaluator. -/

namespace CompoundTrace.RandomTape
open Finset Amplification IntegerQuery
noncomputable section

variable {I : Type} [Fintype I] {A d : ℕ}

def parameter (Q : I → I → ℚ) (ε δ : ℚ) :=
  Fintype.card I + digits Q + ⌈1/ε⌉₊ + (⌈1/δ⌉₊).size

/-- Upper bounds for assignment scans, call counts, median comparison
tables, integer-entry factors, packet and response traffic, tape bits,
total oracle charges, score and bisection comparisons, and output sizes. -/
private def ledger {R : Type} [CommSemiring R] (n t h m r N p l s : R) :=
  2*n + 2*n*n*n*n + r*m + m*r*r + m*N*N*N +
    r*m*(p + 2*l + 1) + l*r + r*m*l + 2*s +
    (2*h+t) + (s + ((3*h+t)*t+1)) + (3*h+t+1)

private def majorant {R : Type} [CommSemiring R] (A d : ℕ) (x : R) :=
  let t := 16*x*x+1
  let h := x*(x+x+1)
  let j := h*2*t
  let m := 2*j+1
  let r := 2*(3*(x+m))+1
  let N := t*x
  let w := N*(x + 3*j*(t+1) + 2) + 1
  let p := N*N*w + N + w + 2
  let l := (A:R)*(p+1)^d
  let s := (l + (N*w+1)) + 3*j*(t+1)*x*t + 1
  ledger x t (h+1) m r N p l s

def polynomial (A d : ℕ) : Polynomial ℕ := majorant A d Polynomial.X

private theorem evaluate (A d x : ℕ) :
    (polynomial A d).eval x = majorant A d x := by
  simp only [polynomial,majorant,ledger,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_natCast,
    Polynomial.eval_X,Polynomial.eval_pow,Nat.cast_id]

def scoreWidth (A d : ℕ) (Q : I → I → ℚ) (ε : ℚ) (k : Degree I) :=
  scoreBits (Fintype.card I) (digits Q) (duration (Fintype.card I) ε) k.val
    (block A d Q ε + (order Q ε * width Q ε + 1))

private def volume (A d : ℕ) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I) :=
  ledger (Fintype.card I) (duration (Fintype.card I) ε) (height (Fintype.card I) (digits Q)+1)
    (Fintype.card (Schedule Q ε)) (Fintype.card (Trials Q ε δ)) (order Q ε)
    (packet (order Q ε) (width Q ε)) (block A d Q ε) (scoreWidth A d Q ε k)

private theorem duration_bound (n : ℕ) (ε : ℚ) :
    duration n ε ≤ 16*n*⌈1/ε⌉₊+1 := by
  apply Nat.succ_le_succ
  apply Nat.ceil_le.mpr
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (1/ε)) (by positivity : 0 ≤ 16*(n:ℚ))
  rw [← mul_div_assoc,mul_one] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

private theorem volume_le (A d : ℕ) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I) :
    volume A d Q ε δ k ≤ (polynomial A d).eval (parameter Q ε δ) := by
  let x := parameter Q ε δ
  let t := 16*x*x+1
  let h := x*(x+x+1)
  let j := h*2*t
  let m := 2*j+1
  let r := 2*(3*(x+m))+1
  let N := t*x
  let w := N*(x + 3*j*(t+1) + 2) + 1
  let p := N*N*w + N + w + 2
  let l := A*(p+1)^d
  let s := (l + (N*w+1)) + 3*j*(t+1)*x*t + 1
  have hn : Fintype.card I ≤ x := by unfold x parameter; omega
  have hb : digits Q ≤ x := by unfold x parameter; omega
  have he : ⌈1/ε⌉₊ ≤ x := by unfold x parameter; omega
  have hd : (⌈1/δ⌉₊).size ≤ x := by unfold x parameter; omega
  have ht : duration (Fintype.card I) ε ≤ t := by
    refine (duration_bound _ _).trans ?_
    unfold t
    gcongr
  have hh : height (Fintype.card I) (digits Q) ≤ h := by
    unfold height h
    gcongr
  have hj : steps (Fintype.card I) (digits Q) (duration (Fintype.card I) ε) ≤ j := by
    unfold steps j
    gcongr
  have hm : Fintype.card (Schedule Q ε) ≤ m :=
    (Fintype.card_fin _).le.trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hj))
  have hr : Fintype.card (Trials Q ε δ) ≤ r := by
    have hs : (Fintype.card (Schedule Q ε)).size ≤ m :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hm
    refine (Fintype.card_fin _).le.trans ?_
    unfold r rounds
    gcongr
  have hN : order Q ε ≤ N := Nat.mul_le_mul ht hn
  have hz : (duration (Fintype.card I) ε+1).size ≤ t+1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.succ_le_succ ht)
  have hw : width Q ε ≤ w := by
    dsimp only [width,w]
    gcongr
  have hp : packet (order Q ε) (width Q ε) ≤ p := by
    unfold packet p
    gcongr
  have hl : block A d Q ε ≤ l := Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (Nat.succ_le_succ hp) d)
  have hk : k.val ≤ x := (Nat.le_of_lt_succ k.isLt).trans hn
  have hs : scoreWidth A d Q ε k ≤ s := by
    unfold scoreWidth scoreBits s
    gcongr
  rw [evaluate]
  change volume A d Q ε δ k ≤ ledger x t (h+1) m r N p l s
  unfold volume ledger
  gcongr

abbrev Calls (Q : I → I → ℚ) (ε δ : ℚ) := Trials Q ε δ × Schedule Q ε

/-- A charge may depend on the full matrix and on the actual block of bits. -/
abbrev Charge (A d : ℕ) := ∀ (n b : ℕ), (Fin n → Fin n → ℕ) → Bits (allowance A d n b) → ℕ

def Charge.Bounded (c : Charge A d) :=
  ∀ (n b : ℕ) (M : Fin n → Fin n → ℕ), (∀ i j, (M i j).size ≤ b) →
    ∀ x, c n b M x ≤ allowance A d n b

variable [LinearOrder I] (O : Oracle A d) (e : I ≃ Fin (Fintype.card I))
  (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)

def totalCharge (c : Charge A d) (ω : Tape A d Q ε δ) :=
  ∑ j : Calls Q ε δ, c (order Q ε) (width Q ε) (matrix e Q ε j.2) (ω j.1)

theorem totalCharge_le (hQ : ∀ i j, 0 ≤ Q i j) {c : Charge A d} (hc : c.Bounded)
    (ω : Tape A d Q ε δ) :
    totalCharge e Q ε δ c ω ≤ Fintype.card (Calls Q ε δ) * block A d Q ε := by
  calc
    _ ≤ ∑ _j : Calls Q ε δ, block A d Q ε :=
      sum_le_sum fun j _ => hc _ _ _ (matrix_width e Q ε hQ j.2) _
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

/-- Resource counts for the full rectangular schedule, even when the
support test could terminate early. Each signed rational reply uses
two magnitude fields and a sign. -/
structure Tables (A d : ℕ) (Q : I → I → ℚ) (ε δ : ℚ) (L : ℕ) : Prop where
  updates : (AssignmentSolver.solve Q).updates ≤ L
  frontierPairs : (AssignmentSolver.solve Q).scans * Fintype.card I * Fintype.card I ≤ L
  calls : Fintype.card (Calls Q ε δ) ≤ L
  medianPairs : Fintype.card (Schedule Q ε × Trials Q ε δ × Trials Q ε δ) ≤ L
  integerFactors : Fintype.card (Schedule Q ε) * order Q ε * order Q ε * order Q ε ≤ L
  traffic : Fintype.card (Calls Q ε δ) *
    (packet (order Q ε) (width Q ε) + 2 * block A d Q ε + 1) ≤ L
  randomBits : block A d Q ε * Fintype.card (Trials Q ε δ) ≤ L
  charges : Fintype.card (Calls Q ε δ) * block A d Q ε ≤ L

theorem tables :
    Tables A d Q ε δ ((polynomial A d).eval (parameter Q ε δ)) := by
  obtain ⟨_,hu,hs⟩ := AssignmentSolver.assignment_bound Q
  have hf := Nat.mul_le_mul_right (Fintype.card I) (Nat.mul_le_mul_right (Fintype.card I) hs)
  have hv := volume_le A d Q ε δ 0
  unfold volume ledger at hv
  constructor
  · omega
  · omega
  · simp only [Calls,Fintype.card_prod]
    omega
  · rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc]
    omega
  · omega
  · simp only [Calls,Fintype.card_prod]
    omega
  · omega
  simp only [Calls,Fintype.card_prod]
  omega

/-- Arithmetic guarantees for every tape, including unsuccessful samples. -/
structure Arithmetic (O : Oracle A d) (e : I ≃ Fin (Fintype.card I))
    (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I) (ω : Tape A d Q ε δ) (L : ℕ) : Prop where
  depth : 2*(height (Fintype.card I) (digits Q)+1) + duration (Fintype.card I) ε ≤ L
  scores :
    let q := normalized (Fintype.card I) (digits Q) (duration (Fintype.card I) ε)
      k.val (answers O e Q ε δ ω)
    ∀ i j, Comparison (q i) (q j) L
  bisection :
    let t := duration (Fintype.card I) ε
    let h := height (Fintype.card I) (digits Q)+1
    let w := least (Fintype.card I) (digits Q) t k.val (answers O e Q ε δ ω)
    ∀ m < 2*h+t, ∃ a b : ℚ, (∀ r, bisect t w (m+r) 0 (2^h) = bisect t w r a b) ∧
      b-a = 2^h / 2^m ∧ Comparison w (((a+b)/2)^t) L
  numerator : (output O e Q ε δ k ω).num.natAbs.size ≤ L
  denominator : (output O e Q ε δ k ω).den.size ≤ L

private theorem widen {x y : ℚ} {B L : ℕ} (h : Comparison x y B) (hb : B ≤ L) :
    Comparison x y L :=
  ⟨h.1,h.2.1.trans hb,h.2.2.trans hb⟩

theorem arithmetic (hQ : ∀ i j, 0 ≤ Q i j) (ω : Tape A d Q ε δ) :
    Arithmetic O e Q ε δ k ω ((polynomial A d).eval (parameter Q ε δ)) := by
  let t := duration (Fintype.card I) ε
  let h := height (Fintype.card I) (digits Q)+1
  let L := (polynomial A d).eval (parameter Q ε δ)
  have hv := volume_le A d Q ε δ k
  unfold volume ledger at hv
  have hz := answers_width O e Q ε δ hQ ω
  obtain ⟨hn,hd⟩ := approximation_digits Q ε k (AssignmentSolver.solve Q).e (answers O e Q ε δ ω)
  constructor
  · omega
  · dsimp only
    intro i j
    exact widen (normalized_comparison (duration_pos _ _) hz k.val i j)
      (show 2 * scoreWidth A d Q ε k ≤ L by omega)
  · dsimp only
    intro m hm
    obtain ⟨a,b,he,hw,hc⟩ := bisect_comparison (duration_pos _ _) hz k.val m
    refine ⟨a,b,he,hw,widen hc ?_⟩
    have hm' : h+m+1 ≤ 3*h+t := by omega
    exact (Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_right t hm'))
      (scoreWidth A d Q ε k)).trans (by unfold h t; omega)
  · exact hn.trans (by omega)
  exact hd.trans (by omega)

/-- One polynomial, independent of the matrix, accuracy, confidence and
degree, bounds the indicated resources. The last cost estimate is conditional
on a per-call bound for the external sampler. -/
theorem oracle_reduction (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let L := (polynomial A d).eval (parameter Q ε δ)
    Tables A d Q ε δ L ∧
    (∀ ω, Arithmetic O e Q ε δ k ω L) ∧
    (∀ c : Charge A d, c.Bounded → ∀ ω, totalCharge e Q ε δ c ω ≤ L) ∧
    (∀ ω, 0 ≤ output O e Q ε δ k ω) ∧
    (rho (lift Q) k = 0 → ∀ ω, output O e Q ε δ k ω = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω => Close ε (rho (lift Q) k) (output O e Q ε δ k ω)) := by
  have ht : Tables A d Q ε δ ((polynomial A d).eval (parameter Q ε δ)) := tables Q ε δ
  exact ⟨ht,arithmetic O e Q ε δ k hQ,
    fun _ hc ω => (totalCharge_le e Q ε δ hQ hc ω).trans ht.charges,
    success O e Q ε δ hQ k he h1 hd⟩

end
end CompoundTrace.RandomTape
