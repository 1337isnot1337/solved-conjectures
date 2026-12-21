import Conjectures.CompoundTraceAssignPolynomial
import Conjectures.CompoundTraceBinaryFinal

/-! Include the exact assignment test in the charged computation.
The sampler and the stored rational requests remain inputs. -/

namespace CompoundTrace.RandomTape.Binary
open AssignmentSolver

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ}
  (S : Sampler A d) (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ)
  (ε δ : ℚ) (k : Degree I)

def evaluate (ω : Tape A d Q ε δ) : Calc :=
  let t := decideFlags Q k
  let a := compute S e Q ε δ k t.constant t.unsupported ω
  ⟨a.out,t.work+a.work⟩

theorem evaluate_spec (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) :
    let F := evaluate S e Q ε δ k
    (∀ ω, (F ω).work ≤ (costPolynomial + workPolynomial A d).eval (parameter Q ε δ) ∧
      0 ≤ read (F ω).out) ∧
    (rho (lift Q) k = 0 → ∀ ω, read (F ω).out = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω => Close ε (rho (lift Q) k) (read (F ω).out)) := by
  obtain ⟨hc,hu,_⟩ := decide_spec hQ k
  obtain ⟨hw,hz,hp⟩ := final S e Q ε δ k hQ he h1 hd hc hu
  refine ⟨fun ω => ⟨?_,(hw ω).2⟩,hz,hp⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (cost_bound hQ k ε δ) (hw ω).1

end CompoundTrace.RandomTape.Binary
