import Conjectures.PCFSurviveTime

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem cost_bound {D b t : ℝ} (hq : 0 < Q) (hb : 0 < b) (ht : 0 < t)
    (size : (U.card:ℝ) ≤ D*Q/R)
    (room : ∀ x ∈ U, b*t*Q ≤ ((spare N A g x).card:ℝ)) :
    cost N A g U ≤ D/b*(1/R/t) := by
  have q' : (0:ℝ) < Q := by exact_mod_cast hq
  have l : 0 < b*t*Q := by positivity
  unfold cost
  refine (sum_le_sum (g:=fun _ => (b*t*Q)⁻¹)
    (fun x h => by simpa only [one_div] using one_div_le_one_div_of_le l (room x h))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

omit [Fintype V] [Fintype C] in
theorem cost_split (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (f : V → Option C) (σ : V → Fin R) (i : ℕ) (T D : Finset V) :
    cost N A g (slot f σ i T) = cost N A g (slot f σ i (T ∩ D)) +
      cost N A g (slot f σ i (T \ D)) := by
  have sub : slot f σ i (T ∩ D) ⊆ slot f σ i T :=
    filter_subset_filter _ inter_subset_left
  have e : slot f σ i (T \ D) = slot f σ i T \ slot f σ i (T ∩ D) := by
    ext x
    simp only [slot,mem_filter,mem_inter,mem_sdiff]
    tauto
  rw [e]
  unfold cost
  rw [add_comm, sum_sdiff sub]

theorem Scale.eps_sq (z : Scale a α ε R q m r J) : ε^2 ≤ α := by
  have h := z.small.trans (z.alpha_max.trans (by norm_num : (1:ℝ)/100000 ≤ 1))
  nlinarith [z.pos,z.small]

end
end PCF
