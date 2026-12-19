import Conjectures.CompoundTraceNetwork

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

def Builds (Q : I → I → ℚ) (t : ℕ) (D : Network I) :=
  Fintype.card D.V = t * Fintype.card I ∧ Sized (lift Q) (lift D.entry) ∧
    transfer (lift D.entry) D.first D.last = allDegrees (lift Q) ^ t

theorem Builds.next {D : Network I} (h : Builds Q t D) :
    Builds Q (t+1) (append D Q) := by
  obtain ⟨hc,hs,ht⟩ := h
  unfold Builds
  rw [append_lift]
  refine ⟨?_,joined_size hs D.last,?_⟩
  · change Fintype.card (D.V ⊕ I) = _
    rw [Fintype.card_sum,hc,Nat.succ_mul]
  change transfer _ (D.first.trans inl) ((Function.Embedding.refl I).trans inr) = _
  rw [multiply,ht,pow_succ]
  rfl

theorem assembled (Q : I → I → ℚ) (m : ℕ) : Builds Q (m+1) (chain Q m) := by
  induction m with
  | zero =>
    rw [chain]
    exact ⟨(one_mul _).symm,fun i j => .inr (.inr ⟨i,j,rfl⟩),
      (pow_one (allDegrees (lift Q))).symm⟩
  | succ m ih => exact ih.next

theorem assemble (Q : I → I → ℚ) (ht : 0 < t) : Builds Q t (chain Q (t-1)) := by
  have h := assembled Q (t-1)
  rwa [Nat.sub_add_cancel ht] at h

omit [DecidableEq I] in
theorem real_permanent (D : Network I) :
    ((Matrix.of (closed D)).permanent : ℝ) = (Matrix.of (lift (closed D))).permanent := by
  simp [Matrix.permanent,lift]

theorem exact_query {D : Network I} (h : Builds Q t D) :
    ((Matrix.of (closed D)).permanent : ℝ) = grand (lift Q) t := by
  rw [real_permanent,closed_lift,← trace_permanent,h.2.2,grand_eq]

theorem nonnegative_query {D : Network I} (h : Builds Q t D) (hp : Positive (lift Q))
    (i j : D.V) : 0 ≤ closed D i j := by
  have hg := wires_pos (h.2.1.pos hp) D.first D.last univ
  rw [← closed_lift] at hg
  exact_mod_cast (show 0 ≤ (closed D i j : ℝ) from hg i j)

end
end CompoundTrace
