import Conjectures.PCFSurviveHit

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}

theorem select_upper (V : Type) [DecidableEq V] [Fintype V] (L : Finset C) (c : C) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w = some c) ≤ (L.card:ℝ)⁻¹ := by
  by_cases e : c ∈ L
  · exact (select_prob V e).le
  have z (w : Equiv.Perm (C ⊕ V)) : select L w ≠ some c := fun h => e (select_mem h)
  simp [prob,z,avg_const]

theorem claims_prob (V : Type) [DecidableEq V] [Fintype V] (L : Finset C)
    (g : V → Option C) (S : Finset V) :
    prob (fun w : Equiv.Perm (C ⊕ V) => select L w ∈ claims g S) ≤
      (singles g S).card * (L.card:ℝ)⁻¹ := by
  let E (d : Option C) (w : Equiv.Perm (C ⊕ V)) := select L w = d
  refine le_trans (prob_mono (F:=fun w => ∃ d ∈ claims g S, E d w)
    (fun w h => ⟨_,h,rfl⟩)) ((prob_exists _ E).trans ?_)
  refine (sum_le_sum (g:=fun _ => (L.card:ℝ)⁻¹) ?_).trans_eq (by simp [claims_card])
  intro d hd
  obtain ⟨c,rfl⟩ := Option.ne_none_iff_exists'.mp (claims_ne hd)
  exact select_upper V L c

def cost (N : V → Finset V) (A : V → Finset C) (g : V → Option C) (U : Finset V) :=
  ∑ x ∈ U, ((spare N A g x).card:ℝ)⁻¹

theorem strikes_avg (N : V → Finset V) (A : V → Finset C) (g : V → Option C)
    (S U : Finset V) :
    avg (fun ω => ((strikes N A g S U ω).card:ℝ)) ≤ (singles g S).card * cost N A g U := by
  unfold strikes cost
  rw [avg_filter,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [prob_coord x (fun w => select (spare N A g x) w ∈ claims g S)]
  exact claims_prob V _ _ _

end
end PCF
