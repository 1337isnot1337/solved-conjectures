import Conjectures.PCFProbUnion

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]

def mix (S : Finset V) (u v : V → W) (x : V) := if x ∈ S then v x else u x

theorem avg_mix (S : Finset V) (f : (V → W) → ℝ) [Nonempty W] :
    avg (fun u => avg (fun v => f (mix S u v))) = avg f := by
  let swap (z : (V → W) × (V → W)) := (mix S z.1 z.2,mix S z.2 z.1)
  have inv : Function.Involutive swap := by
    intro z
    apply Prod.ext <;> funext x <;> by_cases h : x ∈ S <;> simp [swap,mix,h]
  have e := avg_equiv inv.toPerm (fun z => f z.1)
  rw [avg_prod, avg_prod (fun z : (V → W) × (V → W) => f z.1)] at e
  simp only [avg_const] at e
  exact e

theorem prob_mix (S : Finset V) (E : (V → W) → Prop) [Nonempty W] :
    prob (fun z : (V → W) × (V → W) => E (mix S z.1 z.2)) = prob E := by
  rw [prob_bind]
  exact avg_mix S (fun u => if E u then 1 else 0)

theorem prob_split [Nonempty W] (S : Finset V) (E B : (V → W) → Prop) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ u, ¬ B u →
      prob (fun v : V → W => E (fun x => if x ∈ S then v x else u x)) ≤ b) :
    prob E ≤ prob B + b := by
  rw [← prob_mix S E]
  exact prob_condition _ B hb h

end
end PCF
