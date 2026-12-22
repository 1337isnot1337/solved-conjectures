import Conjectures.CompoundTraceInteger

/-! A finite random-bit interface for the integer permanent reduction.
The same block of fair bits serves every grid point in a trial. Different
trials use disjoint blocks. The oracle supplies a fixed-accuracy sampler
with a bound on bits read and returned. Its implementation is external. -/

namespace CompoundTrace.RandomTape
open Finset Amplification IntegerQuery
noncomputable section

abbrev Bits (b : ℕ) := Fin b → Bool

def fair {Ω : Type} [Fintype Ω] (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

theorem fair_law {Ω : Type} [Fintype Ω] [Nonempty Ω] : Law (fair (Ω:=Ω)) := by
  have h : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr h.le,?_⟩
  rw [show (fair (Ω:=Ω)) = fun _ => (Fintype.card Ω : ℝ)⁻¹ from rfl,
    sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h.ne']

theorem fair_blocks {Ω : Type} [Fintype Ω] (m : ℕ) :
    independent (fair (Ω:=Ω)) m = fair := by
  funext x
  simp only [independent,fair,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,inv_pow]

/-- One bit for each entry bit, plus unary dimensions and two separators. -/
def packet (n b : ℕ) := n * n * b + n + b + 2

def allowance (A d n b : ℕ) := A * (packet n b + 1)^d

structure Reply (L : ℕ) where
  value : ℚ
  width : value.num.natAbs.size ≤ L ∧ value.den.size ≤ L

/-- Only the bit budgets and the probability of a good answer are specified.
No bound on the time to evaluate a function follows from its type. -/
structure Oracle (A d : ℕ) where
  draw : ∀ (n b : ℕ), (Fin n → Fin n → ℕ) → Bits (allowance A d n b) →
    Reply (allowance A d n b)
  correct : ∀ (n b : ℕ) (M : Fin n → Fin n → ℕ), (∀ i j, (M i j).size ≤ b) →
    3/4 ≤ chance fair (fun ω => Good M (draw n b M ω).value)

/-- The precision parameter is rational throughout the computation. -/
def rounds (m : ℕ) (δ : ℚ) := (⌈1/δ⌉₊).size + m.size

theorem rounds_eq (m : ℕ) (δ : ℚ) : confidenceExponent m (δ : ℝ) = rounds m δ := by
  have h : ⌈1/(δ:ℝ)⌉₊ = ⌈1/δ⌉₊ := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (1/δ))
    exact Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (1/(δ:ℝ)))
  rw [confidenceExponent,h,rounds]

private theorem reindex {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (e : J ≃ Fin n) (M : J → J → ℕ) :
    (Matrix.of M).permanent =
      (Matrix.of (fun i j => M (e.symm i) (e.symm j))).permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp only [Matrix.of_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]

variable {I : Type} [Fintype I] {A d : ℕ}

/-- The order and common integer entry width of all requests. -/
def order (_Q : I → I → ℚ) (ε : ℚ) := duration (Fintype.card I) ε * Fintype.card I

def width (Q : I → I → ℚ) (ε : ℚ) :=
  let t := duration (Fintype.card I) ε
  order Q ε * (digits Q + 3 * steps (Fintype.card I) (digits Q) t * (t+1).size + 2) + 1

def block (A d : ℕ) (Q : I → I → ℚ) (ε : ℚ) := allowance A d (order Q ε) (width Q ε)

variable [LinearOrder I]

/-- Enumerate layers by concatenating the input row enumeration. -/
private def layout (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) :
    (m : ℕ) → (chain Q m).V ≃ Fin ((m+1)*Fintype.card I)
  | 0 => e.trans (finCongr (one_mul _).symm)
  | m+1 => (Equiv.sumCongr (layout e Q m) e).trans
      (finSumFinEquiv.trans (finCongr (Nat.succ_mul _ _).symm))

def index (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε : ℚ) (a : Schedule Q ε) :
    (request Q ε a).V ≃ Fin (order Q ε) :=
  let t := duration (Fintype.card I) ε
  (layout e (input Q (digits Q) t a) (t-1)).trans
    (finCongr (congrArg (· * Fintype.card I) (Nat.sub_add_cancel (duration_pos _ _))))

variable (O : Oracle A d) (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε δ : ℚ)

def matrix (a : Schedule Q ε) (i j : Fin (order Q ε)) :=
  let f := (index e Q ε a).symm
  integer (closed (request Q ε a)) (f i) (f j)

theorem matrix_width (hQ : ∀ i j, 0 ≤ Q i j) (a : Schedule Q ε) (i j : Fin (order Q ε)) :
    (matrix e Q ε a i j).size ≤ width Q ε :=
  (request_width hQ ε a).1 _ _

def raw (ω : Bits (block A d Q ε)) (a : Schedule Q ε) :=
  (O.draw (order Q ε) (width Q ε) (matrix e Q ε a) ω).value

theorem raw_good (hQ : ∀ i j, 0 ≤ Q i j) (a : Schedule Q ε) :
    3/4 ≤ chance fair (fun ω =>
      Good (integer (closed (request Q ε a))) (raw O e Q ε ω a)) := by
  unfold Good
  rw [reindex (index e Q ε a)]
  exact O.correct _ _ _ (matrix_width e Q ε hQ a)

abbrev Trials := Samples (3 * rounds (Fintype.card (Schedule Q ε)) δ)

abbrev Tape (A d : ℕ) (Q : I → I → ℚ) (ε δ : ℚ) :=
  Trials Q ε δ → Bits (block A d Q ε)

omit [LinearOrder I] in
theorem tape_size :
    Fintype.card (Tape A d Q ε δ) =
      2 ^ (block A d Q ε * Fintype.card (Trials Q ε δ)) := by
  simp only [Tape,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_mul]

def answers (ω : Tape A d Q ε δ) :=
  Amplification.estimates (rounds (Fintype.card (Schedule Q ε)) δ)
    (fun x a => raw O e Q ε x a / scale (closed (request Q ε a))) ω

theorem answers_width (hQ : ∀ i j, 0 ≤ Q i j) (ω : Tape A d Q ε δ) :
    ReplyBits (answers O e Q ε δ ω) (block A d Q ε + (order Q ε * width Q ε + 1)) := by
  apply Amplification.reply_bits
  intro x
  apply IntegerQuery.replies hQ (raw O e Q ε x)
  intro a
  exact (O.draw _ _ (matrix e Q ε a) x).width

def output (k : Degree I) (ω : Tape A d Q ε δ) :=
  approximation Q ε k (AssignmentSolver.solve Q).e (answers O e Q ε δ ω)

/-- A uniform tape suffices for the whole reduction. The input enumeration
may be the identity for a matrix on Fin n. -/
theorem success (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I)
    (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    (∀ ω, 0 ≤ output O e Q ε δ k ω) ∧
    (rho (lift Q) k = 0 → ∀ ω, output O e Q ε δ k ω = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω => Close ε (rho (lift Q) k) (output O e Q ε δ k ω)) := by
  have h := integer_reduction hQ k he h1 (by exact_mod_cast hd : 0 < (δ:ℝ))
    fair_law (raw O e Q ε) (raw_good O e Q ε hQ)
  dsimp only at h
  rw [rounds_eq,fair_blocks] at h
  exact h

end
end CompoundTrace.RandomTape
