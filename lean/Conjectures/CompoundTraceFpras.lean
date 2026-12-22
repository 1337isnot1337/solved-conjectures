import Conjectures.CompoundTraceMetadata
import Conjectures.CompoundTraceJSVPackets

/-! The randomized approximation for the Perron root of a permanental
compound. The counted work uses binary arithmetic, random bits and
indexed table operations, with the input dimensions and field widths
available. The algorithm uses the explicit matching sampler. -/

namespace CompoundTrace.RandomTape
open CompoundTrace.RandomTape.Binary

noncomputable def budgetFor (A d : ℕ) : Polynomial ℕ :=
  setupPoly A d + Binary.totalPolynomial A d

variable {A d : ℕ} (S : Sampler A d) {I : Type} [Fintype I] [LinearOrder I]
  (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)

def runOn (ω : Tape A d Q ε δ) : Calc :=
  let y := prepared S e Q ε δ k ω
  ⟨y.out,traversal Q ε δ k A d + y.work⟩

theorem boundFor (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) :
    let F := runOn S e Q ε δ k
    (∀ ω, (F ω).work ≤ (budgetFor A d).eval (inputSize Q ε δ) ∧ 0 ≤ read (F ω).out) ∧
    ((AssignmentSolver.decideFlags Q k).unsupported = true ↔ rho (lift Q) k = 0) ∧
    (rho (lift Q) k = 0 → ∀ ω, read (F ω).out = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω =>
      (1-(ε:ℝ))*rho (lift Q) k ≤ read (F ω).out ∧
      (read (F ω).out : ℝ) ≤ (1+(ε:ℝ))*rho (lift Q) k) := by
  obtain ⟨hc,hz,hp⟩ := prepared_spec S e Q ε δ k hQ he he' hd
  refine ⟨fun ω => ⟨?_,(hc ω).2⟩,AssignmentSolver.decide_zero hQ k,hz,hp⟩
  rw [budgetFor,Polynomial.eval_add]
  exact Nat.add_le_add (traversal_bound Q ε δ k he hd A d) (hc ω).1

noncomputable def workBound := budgetFor JSV.coefficient JSV.exponent

def algorithm := runOn JSV.sampler e Q ε δ k

/-- A common polynomial bounds work on every tape. The output is a
nonnegative rational. The same algorithm covers all compound degrees
and detects a zero root without a probability of error. -/
theorem fpras (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) :
    let F := algorithm e Q ε δ k
    (∀ ω, (F ω).work ≤ workBound.eval (inputSize Q ε δ) ∧ 0 ≤ read (F ω).out) ∧
    ((AssignmentSolver.decideFlags Q k).unsupported = true ↔ rho (lift Q) k = 0) ∧
    (rho (lift Q) k = 0 → ∀ ω, read (F ω).out = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω =>
      (1-(ε:ℝ))*rho (lift Q) k ≤ read (F ω).out ∧
      (read (F ω).out : ℝ) ≤ (1+(ε:ℝ))*rho (lift Q) k) :=
  boundFor JSV.sampler e Q ε δ k hQ he he' hd

end CompoundTrace.RandomTape
