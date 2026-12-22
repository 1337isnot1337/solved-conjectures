import Conjectures.CompoundTraceFirstWire
import Conjectures.CompoundTraceFactor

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


theorem sharp (hE : Positive E) (a b : J ↪ I) :
    radius (transfer E a b) ≤ 2^(Fintype.card J-1) * (transfer E a b).trace := by
  rcases isEmpty_or_nonempty J with h|h
  · simpa only [Fintype.card_eq_zero_iff.mpr h,Nat.zero_sub] using trace_lower hE a b
  obtain ⟨j⟩ := h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z,hz,hu⟩ := unroll hE a b j hε
  have hm := scaled_le (transfer_nn hE a b) (d:=fun X => ∏ i ∈ X, z i)
    (fun _ => prod_pos (fun i _ => hz i))
  rw [scaled_eq] at hm
  rw [trace_eq]
  exact hm.trans hu

theorem lower (hE : Positive E) (ht : 0 < t) :
    radius (allDegrees E)^t ≤ 2^(Fintype.card I-1) * (allDegrees E ^ t).trace := by
  rw [← radius_power _ ht]
  obtain ⟨D,fD,dD,B,x,y,_,hs,he⟩ := layers ht E
  rw [← he]
  exact sharp (hs.pos hE) x y

def coefficient (n : ℕ) := (n.factorial : ℝ) / (n:ℝ)^n

theorem coefficient_bound (n : ℕ) : coefficient n * 2^(n-1) ≤ 1 := by
  have hp : 0 < (n:ℝ)^n := by
    by_cases hn : n = 0
    · simp [hn]
    exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
  rw [coefficient,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  exact_mod_cast factorial_bound n

theorem coefficient_lower (hE : Positive E) (ht : 0 < t) :
    coefficient (Fintype.card I) * radius (allDegrees E)^t ≤ (allDegrees E ^ t).trace := by
  have hc (n : ℕ) : 0 ≤ coefficient n :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hz : 0 ≤ (allDegrees E ^ t).trace := by
    obtain ⟨D,fD,dD,B,x,y,_,hs,he⟩ := layers ht E
    rw [← he,trace_eq]
    exact nonneg (wires_pos (hs.pos hE) _ _ _) (fun _ => le_rfl) (fun _ => le_rfl) _ _
  refine (mul_le_mul_of_nonneg_left (lower hE ht) (hc _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (coefficient_bound _) hz).trans_eq (one_mul _)

end
end CompoundTrace
