import Conjectures.CompoundTraceScale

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

theorem zeroth (E : I → I → ℝ) :
    (compound E 0).trace = 1 ∧ rho E 0 = 1 := by
  let e : Face I 0 := ⟨univ,Fin.ext (by simp [degree,kept])⟩
  have he (x : Face I 0) : active x = ∅ :=
    card_eq_zero.mp (active_card x)
  have he' (x : Face I 0) : x = e := by
    apply (index 0).injective
    exact Subtype.ext ((he x).trans (he e).symm)
  let _ : Unique (Face I 0) := ⟨⟨e⟩,he'⟩
  have ha (x y : Face I 0) : compound E 0 x y = 1 := by
    change allDegrees E x.val y.val = 1
    rw [all_entry]
    change perfect E (active x) (active y) = 1
    rw [he x,he y,perfect_empty]
  have ht : (compound E 0).trace = 1 := by
    simp only [Matrix.trace,Matrix.diag_apply,ha,sum_const,card_univ,Fintype.card_unique,one_smul]
  refine ⟨ht,le_antisymm ?_ ?_⟩
  · have h0 := radius_mass (A := compound E 0) (fun i j => (ha i j).symm ▸ zero_le_one)
    simpa only [rho,mass,ha,sum_const,card_univ,Fintype.card_unique,one_smul] using h0
  have h0 := trace_bound (compound E 0)
  rw [ht,Fintype.card_unique,Nat.cast_one,one_mul] at h0
  exact h0

theorem trace_nn (hE : Positive E) (k : Degree I) : 0 ≤ (compound E k).trace :=
  sum_nonneg fun i _ => compound_nn hE k i i

theorem grand_pos (hE : Positive E) : 1 ≤ grand E 1 := by
  simp only [grand,pow_one]
  exact ((zeroth E).1.symm.le).trans
    (single_le_sum (f := fun k => (compound E k).trace) (fun k _ => trace_nn hE k) (mem_univ _))

theorem limited (hE : Positive E) (k : Degree I) :
    rho E k ≤ 2 ^ Fintype.card I * grand E 1 := by
  refine (rho_le E k).trans ?_
  rw [peak_eq,grand_eq]
  simpa only [pow_one] using (uniform hE (t:=1) (by decide)).1

end
end CompoundTrace
