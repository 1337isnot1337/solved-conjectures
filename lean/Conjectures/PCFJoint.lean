import Conjectures.PCFPerTape
import Conjectures.PCFBound

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]
variable {W : Type} [Fintype W] [Nonempty W] {draw : V → W → Option C}
  {u : V → W} {D : Finset (Finset V)}

theorem joint_bound (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (simple : Simple N) (degree : ∀ x, (N x).card ≤ Q)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (fun u : V → Bundle V C W R =>
      ¬ Sufficient (uniformMask A draw R J) u (resultColor N A draw r u) T ε) ≤
    prob (fun x : (V → W) × (V → Fin R) =>
      ¬ Fine N A I B (keep N (proposals draw x.1)) x.2 Q a α ε T) + perCost a ε R Q T.card := by
  rw [← prob_equiv (assemble V C W R)]
  refine prob_condition _ _ (by unfold perCost; positivity) ?_
  rintro ⟨u,σ⟩ h
  exact per_tape z d (Classical.byContradiction h) simple degree hs blocks

theorem test_prob {L M : ℕ} {K ξ : ℝ} {T₀ : Finset (Finset V)}
    (z : Scale a α ε R q m r J) (d : FirstLaw A Q α draw)
    (data : Data N A T₀ D Q L M K ξ) (budget : 8*ξ*((J+1:ℕ):ℝ)^4 ≤ ε*log 2)
    (hs : T.card ≤ Q) (blocks : Blocks N A Q a I B) :
    prob (badTest (R:=R) N A D draw r J ε T) ≤
    prob (fun x : (V → W) × (V → Fin R) =>
      ¬ Fine N A I B (keep N (proposals draw x.1)) x.2 Q a α ε T) + perCost a ε R Q T.card +
      exp (-(ε*log 2/2)*T.card) := by
  have m := d.mask (by linarith [z.alpha_max]) R J
  have o := m.overload_bound d.pos data.small data.small_inc data.budget budget T
  have h := joint_bound z d data.simple data.degree hs blocks
  refine (prob_mono ?_).trans ((prob_or _ _).trans (add_le_add h o))
  intro u e
  by_contra! n
  exact e n

end
end PCF
