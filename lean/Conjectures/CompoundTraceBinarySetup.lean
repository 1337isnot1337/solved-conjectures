import Conjectures.CompoundTraceBinaryDimensions

/-! Prepare the dimensions and rational request vectors, solve the
assignment and run the permanent reduction. The bit and table-operation
bound includes the sampler's stated charges and one step per random bit.
The external sampler still has to provide its own algorithm and prove
that its charges account for its work. -/

namespace CompoundTrace.RandomTape.Binary
open AssignmentSolver

private def widths : List ℕ → ℕ × ℕ
  | w::v::_ => (w,v)
  | _ => (0,0)

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ}
  (S : Sampler A d) (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ)
  (ε δ : ℚ) (k : Degree I)

private def fill (w : ℕ) : Requests Q ε :=
  Vector.ofFn fun a : Schedule Q ε =>
    let u := index e Q ε a
    Vector.ofFn fun i : Fin (order Q ε) =>
      Vector.ofFn fun j : Fin (order Q ε) =>
        entryCalc e Q w a (u.symm i) (u.symm j)

def prepared (ω : Tape A d Q ε δ) : Calc :=
  let p := dimensionsOf Q ε δ k A d
  let z := widths p.widths
  let v := fill e Q ε z.2
  let y := storedEval S Q ε δ k ω v z.1
  ⟨y.out,p.work+buildWork Q ε v+2+y.work+block A d Q ε*Fintype.card (Trials Q ε δ)⟩

theorem prepared_eq (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (hd : 0 < δ)
    (ω : Tape A d Q ε δ) :
    let y := evaluate S e Q ε δ k ω
    prepared S e Q ε δ k ω =
      ⟨y.out,(dimensionsOf Q ε δ k A d).work+buildWork Q ε (materialize e Q ε)+2+y.work+
        block A d Q ε*Fintype.card (Trials Q ε δ)⟩ := by
  have hg : fill e Q ε (inputWidth Q ε) = materialize e Q ε := rfl
  simp only [prepared,dimensions_eq Q ε δ k A d he hd,widths,hg,stored_eq S e Q ε δ k ω hQ]

noncomputable def totalPolynomial (A d : ℕ) :=
  setupPoly A d + 2 + (costPolynomial + workPolynomial A d) + polynomial A d

private theorem mono_eval (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add,Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n a =>
    rw [Polynomial.eval_monomial,Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

omit [LinearOrder I] in
theorem parameter_le : parameter Q ε δ ≤ inputSize Q ε δ := by unfold inputSize; omega

/-- The input representation supplies the matrix order, the index
enumeration and field widths. The tape is fair, and each trial reuses its
block across the grid. The work and output sign bounds hold on all tapes. -/
theorem prepared_spec (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let F := prepared S e Q ε δ k
    (∀ ω, (F ω).work ≤ (totalPolynomial A d).eval (inputSize Q ε δ) ∧
      0 ≤ read (F ω).out) ∧
    (rho (lift Q) k = 0 → ∀ ω, read (F ω).out = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω => Close ε (rho (lift Q) k) (read (F ω).out)) := by
  obtain ⟨hw,hz,hp⟩ := evaluate_spec S e Q ε δ k hQ he h1 hd
  have hc : Tables A d Q ε δ ((polynomial A d).eval (parameter Q ε δ)) := tables Q ε δ
  have hi := parameter_le Q ε δ
  simp only [prepared_eq S e Q ε δ k hQ he hd]
  refine ⟨fun ω => ⟨?_,(hw ω).2⟩,hz,hp⟩
  rw [totalPolynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,
    Polynomial.eval_ofNat]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_right (setup_bound Q ε δ k e hQ he hd A d) _)
      ((hw ω).1.trans (mono_eval _ hi))) (hc.randomBits.trans (mono_eval _ hi))

end CompoundTrace.RandomTape.Binary
