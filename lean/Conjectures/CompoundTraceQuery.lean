import Conjectures.CompoundTraceChain

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

abbrev Tests (I : Type) [Fintype I] (b t : ℕ) := Grid (Fintype.card I) b t

def input (Q : I → I → ℚ) (b t : ℕ) (a : Tests I b t) :=
  fun i j => scalar _ _ _ a * Q i j

def query (Q : I → I → ℚ) (b t : ℕ) (a : Tests I b t) :=
  chain (input Q b t a) (t-1)

omit [DecidableEq I] in
theorem cast_input (Q : I → I → ℚ) (a : Tests I b t) :
    lift (input Q b t a) = stretch (lift Q) (point _ _ _ a) := by
  funext i j
  rw [lift,input,Rat.cast_mul,cast_scalar]
  rfl

theorem order (Q : I → I → ℚ) (ht : 0 < t) (a : Tests I b t) :
    Fintype.card (query Q b t a).V = t * Fintype.card I :=
  (assemble (input Q b t a) ht).1

theorem query_nn (h : Positive (lift Q)) (ht : 0 < t) (a : Tests I b t) :
    ∀ i j, 0 ≤ closed (query Q b t a) i j := by
  apply nonnegative_query (assemble (input Q b t a) ht)
  rw [cast_input]
  exact h.stretch (point_pos a)

def permanent (D : Network I) : ℚ := (Matrix.of (closed D)).permanent

theorem query_value (Q : I → I → ℚ) (ht : 0 < t) (a : Tests I b t) :
    (permanent (query Q b t a) : ℝ) = grand (stretch (lift Q) (point _ _ _ a)) t := by
  rw [← cast_input]
  exact exact_query (assemble _ ht)

/-- Constant relative precision needed from each call. -/
def Succeeds (D : Network I) (z : ℚ) :=
  3/4 * permanent D ≤ z ∧ z ≤ 5/4 * permanent D

theorem estimates (ht : 0 < t) (z : Tests I b t → ℚ)
    (hz : ∀ i, Succeeds (query Q b t i) (z i)) :
    GridData (lift Q) b t (fun i => z i) := by
  intro i
  rw [Accurate,← query_value Q ht i]
  obtain ⟨hl,hu⟩ := hz i
  constructor
  · have h := (Rat.cast_le (K:=ℝ)).mpr hl
    push_cast at h
    exact h
  have h := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at h
  exact h

end
end CompoundTrace
