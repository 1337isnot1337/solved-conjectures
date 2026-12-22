import Conjectures.CompoundTraceScaled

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


theorem trace_lower (hE : Positive E) (a b : J ↪ I) :
    radius (transfer E a b) ≤ 2^Fintype.card J * (transfer E a b).trace := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d,hd,hq⟩ := scaling hE a b hε
  exact (scaled_le (transfer_nn hE a b) hd).trans hq

/-- Two-sided estimate uniform in the time and the degree. The matching
inequalities charge a factor of two per boundary pair, independent of
the number of layers. -/
theorem uniform (hE : Positive E) (ht : 0 < t) :
    radius (allDegrees E)^t ≤ 2^Fintype.card I * (allDegrees E ^ t).trace ∧
    (allDegrees E ^ t).trace ≤ 2^Fintype.card I * radius (allDegrees E)^t := by
  rw [← radius_power _ ht]
  obtain ⟨D,fD,dD,A,x,y,_,hs,he⟩ := layers ht E
  constructor
  · rw [← he]
    exact trace_lower (hs.pos hE) x y
  simpa only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] using
    trace_bound (allDegrees E ^ t)

end
end CompoundTrace
