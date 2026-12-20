import Conjectures.ABSSNearGroup

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable (A : Round S) {τ γ t r : ℝ} {b : Bool} {x i j C D : V}

abbrev failure (good : (V → Option V) → Prop) :=
  chance (law (prop A.P A.θ)) (fun ω => ¬good ω)

theorem failure_and {E F : (V → Option V) → Prop} {u v : ℝ}
    (he : A.failure E ≤ u) (hf : A.failure F ≤ v) :
    A.failure (fun ω => E ω ∧ F ω) ≤ u + v := by
  have hp := law_nonneg A.prop_pos
  refine le_trans ?_ ((chance_or hp (fun ω => ¬E ω) (fun ω => ¬F ω)).trans
    (add_le_add he hf))
  exact chance_mono hp fun _ h => not_and_or.mp h

theorem failure_all {F : V → (V → Option V) → Prop} {U : Finset V} {u v : ℝ}
    (hv : 0 ≤ v) (size : (U.card:ℝ) ≤ u) (hf : ∀ x ∈ U, A.failure (F x) ≤ v) :
    A.failure (fun ω => ∀ x ∈ U, F x ω) ≤ u*v := by
  have hp := law_nonneg A.prop_pos
  refine le_trans ?_ ((chance_exists hp U (fun x ω => ¬F x ω)).trans
    ((sum_le_sum hf).trans ?_))
  · exact chance_mono hp fun ω h => by
      obtain ⟨x,hx⟩ := not_forall.mp h
      exact ⟨x,not_imp.mp hx⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right size hv

structure Rarity (τ γ t r : ℝ) : Prop where
  limits : A.Limits τ γ t
  thin : A.Thin τ
  trial : 2*exp (-(t*γ)/2) ≤ r
  group : A.rejectRisk (2*A.B) γ ≤ r
  row : A.rejectRisk A.d γ ≤ r
  col : A.rejectRisk A.Q γ ≤ r

variable {A} (h : A.Rarity τ γ t r)
include h

theorem Rarity.r0 : 0 ≤ r := le_trans (by positivity) h.trial

omit h in
theorem part_size (b : Bool) (C : V) :
    ((S.part b C).card:ℝ) ≤ 2*A.B := by
  apply le_trans _ (A.sh.small C)
  exact_mod_cast card_le_card fun _ m => G.mem_group.mpr (G.mem_pool.mp m).2

theorem Rarity.trial_prob {I : Type} {E : Trial V I} (s : E.Sparse A τ) :
    A.failure (E.near A γ) ≤ r :=
  (s.rare h.limits.t0 h.limits.τ0 h.limits.bound h.limits.prob).trans h.trial

theorem Rarity.track_prob {b : Bool} {U : Finset V} {u : ℝ} (sub : U ⊆ S.live b)
    (size : (U.card:ℝ) ≤ u) (pos : 0 < u) (wide : 1 ≤ τ*u) (price : A.rejectRisk u γ ≤ r) :
    A.failure (A.track γ b U u) ≤ 2*r := by
  rw [two_mul]
  exact A.failure_and (h.trial_prob (A.tally_sparse sub size pos wide))
    ((A.few_prob sub size h.limits.rej).trans price)

end Round

end
end ABSS
