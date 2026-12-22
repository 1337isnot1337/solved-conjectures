import Conjectures.PCFProbSplit
import Conjectures.CliqueFreePackingLocal

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]

def Reads (S : Finset V) (E : (V → W) → Prop) :=
  ∀ u v, (∀ x ∈ S, u x = v x) → (E u ↔ E v)

theorem prob_separate {S : Finset V} {E F : (V → W) → Prop}
    (hE : Reads S E) (hF : ∀ u v, (∀ x ∉ S, u x = v x) → (F u ↔ F v)) :
    prob (fun ω => E ω ∧ F ω) = prob E * prob F := by
  rw [← prob_mix S,prob_bind]
  have h (u : V → W) :
      prob (fun v => E (mix S u v) ∧ F (mix S u v)) =
      prob E * (if F u then 1 else 0) := by
    have e (v) : (E (mix S u v) ∧ F (mix S u v)) ↔ E v ∧ F u :=
      and_congr (hE _ _ fun x hx => by simp [mix,hx]) (hF _ _ fun x hx => by simp [mix,hx])
    by_cases f : F u
    · simp only [e,f,and_true,ite_true,mul_one]
    simp [e,f,prob,avg_const]
  simp only [h,avg_mul]
  rfl

theorem prob_indep {S T : Finset V} {E F : (V → W) → Prop}
    (hE : Reads S E) (hF : Reads T F) (hd : Disjoint S T) :
    prob (fun ω => E ω ∧ F ω) = prob E * prob F :=
  prob_separate hE fun u v h => hF u v fun x hx => h x fun e => disjoint_left.mp hd e hx

theorem prob_all_indep {ι : Type} (U : Finset ι) (S : ι → Finset V)
    (E : ι → (V → W) → Prop) (loc : ∀ i ∈ U, Reads (S i) (E i))
    (hd : Set.PairwiseDisjoint ↑U S) :
    prob (fun ω => ∀ i ∈ U, E i ω) = ∏ i ∈ U, prob (E i) := by
  induction U using Finset.induction_on with
  | empty => simp [prob,avg_const]
  | @insert i T hi ih =>
    have sub : (T : Set ι) ⊆ ↑(insert i T) := fun _ h => mem_insert_of_mem h
    have l := loc i (mem_insert_self _ _)
    simp only [forall_mem_insert,prod_insert hi]
    rw [prob_separate l,ih (fun j hj => loc j (sub hj)) (fun _ ha _ hb => hd (sub ha) (sub hb))]
    intro u v h
    refine forall_congr' fun j => forall_congr' fun hj => loc j (sub hj) u v fun x hx => h x ?_
    exact fun e => disjoint_left.mp (hd (mem_insert_self _ _) (sub hj)
      (by rintro rfl; contradiction)) e hx

end
end PCF
