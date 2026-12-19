import Conjectures.CompoundTraceSharp

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}


def rho (E : I → I → ℝ) (k : Degree I) := radius (compound E k)

def peak (E : I → I → ℝ) :=
  univ.sup' (show (univ : Finset (Degree I)).Nonempty from
    ⟨⟨0,Nat.succ_pos _⟩,mem_univ _⟩) (rho E)

def grand (E : I → I → ℝ) (t : ℕ) := ∑ k : Degree I, (compound E k ^ t).trace

theorem rho_le (E : I → I → ℝ) (k : Degree I) : rho E k ≤ peak E :=
  le_sup' (rho E) (mem_univ _)

theorem peak_eq (E : I → I → ℝ) : peak E = radius (allDegrees E) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun k _ => cut_le (separated E) k
  have h0 := (radius_nn _).trans (rho_le E ⟨0,Nat.succ_pos _⟩)
  exact cut_max (separated E) h0 (rho_le E)

theorem grand_eq (E : I → I → ℝ) (t : ℕ) : grand E t = (allDegrees E ^ t).trace :=
  (trace_split (separated E) t).symm

/-- The full-degree estimate for the sum of traces, including periodic
and reducible inputs. No hypothesis on the diagonal or the support. -/
theorem estimate (hE : Positive E) (ht : 0 < t) :
    coefficient (Fintype.card I) * peak E ^ t ≤ grand E t ∧
      grand E t ≤ 2^Fintype.card I * peak E ^ t := by
  rw [peak_eq,grand_eq]
  exact ⟨coefficient_lower hE ht,(uniform hE ht).2⟩

theorem stronger (hE : Positive E) (ht : 0 < t) :
    peak E ^ t ≤ 2^(Fintype.card I-1) * grand E t := by
  rw [peak_eq,grand_eq]
  exact lower hE ht

/-- A single ordinary permanent on exactly t times the original number of
vertices suffices. Each entry before closing the last layer is either an
original entry, zero, or one. Closing adds the unit wires. -/
theorem ordinary (hE : Positive E) (ht : 0 < t) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : J → J → ℝ) (u v : I ↪ J),
      Fintype.card J = t*Fintype.card I ∧ Sized E A ∧ Positive (wires A u v univ) ∧
      grand E t = (Matrix.of (wires A u v univ)).permanent := by
  rw [grand_eq]
  exact reduction hE ht

end
end CompoundTrace
