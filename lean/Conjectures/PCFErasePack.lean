import Conjectures.PCFProbLocal
import Conjectures.PCFPickCard
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {I V W : Type}

def pack (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (ω : V → W) :=
  U.powerset.filter fun F : Finset I => Set.PairwiseDisjoint ↑F S ∧ ∀ i ∈ F, E i ω

theorem pack_size {U F : Finset I} {S : I → Finset V} {E : I → (V → W) → Prop}
    {ω : V → W} (h : F ∈ pack U S E ω) :
    2 ^ F.card ≤ (pack U S E ω).card := by
  obtain ⟨m,d,p⟩ := mem_filter.mp h
  rw [← card_powerset]
  apply card_le_card
  intro G hG
  have sub := mem_powerset.mp hG
  exact mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp m)),
    fun _ ha _ hb => d (sub ha) (sub hb),fun i hi => p i (sub hi)⟩

theorem power_sum (U : Finset I) (a : ℝ) :
    ∑ F ∈ U.powerset, a ^ F.card = (1+a)^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [sum_powerset_insert hi,ih,card_insert_of_notMem hi,pow_succ,mul_add,mul_one,
      ← ih,sum_mul]
    congr 1
    refine sum_congr rfl fun F hF => ?_
    rw [card_insert_of_notMem (fun e => hi (mem_powerset.mp hF e)),pow_succ]

variable [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]

theorem pack_avg (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {a : ℝ} (ha : 0 ≤ a)
    (rare : ∀ i ∈ U, prob (E i) ≤ a) :
    avg (fun ω => ((pack U S E ω).card:ℝ)) ≤ exp (U.card*a) := by
  unfold pack
  rw [avg_filter]
  refine le_trans (b:=∑ F ∈ U.powerset, a ^ F.card) (sum_le_sum ?_) ?_
  · intro F hF
    have sub := mem_powerset.mp hF
    change prob (fun ω => Set.PairwiseDisjoint ↑F S ∧ ∀ i ∈ F, E i ω) ≤ _
    by_cases hd : Set.PairwiseDisjoint ↑F S
    · simp only [hd,true_and]
      rw [prob_all_indep F S E (fun i hi => loc i (sub hi)) hd]
      exact (prod_le_prod₀ (fun _ _ => prob_nonneg _) (fun i hi =>
        rare i (sub hi))).trans_eq (prod_const _)
    · simp [hd,prob,avg_const,pow_nonneg ha]
  rw [power_sum,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp a]) _

end
end PCF
