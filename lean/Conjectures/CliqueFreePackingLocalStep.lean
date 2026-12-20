import Conjectures.CliqueFreePackingAdjustmentBounds
import Conjectures.CliqueFreePackingScalarRoom

/-!
# Reducing the local step to operations and numerical bounds

The current histories supply the balanced proposal matrices.
The operations determine the independent adjustment flags and
their baselines. It remains to provide the local operations and to
check scalar inequalities that do not mention these operations or
any particular graph.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Iteration
open scoped Classical
noncomputable section

structure NumericalStep (k R Δ : ℕ) (θ p Λ μ U L P H r u α E m n β : ℝ) : Prop where
  hk : 0 < k
  hμ : 0 < μ
  hP : 1 ≤ P
  small : μ ≤ P
  hU : 1 ≤ U
  hL : 0 ≤ L
  theta : θ ≤ 1/6
  cap : 2*θ*p*μ < 1
  load : 2*θ*p*Λ ≤ 1/2
  flags : 4*U*(2*θ*p*L) ≤ 1
  penalty : 1+Λ/8 ≤ Λ
  entropy : 1+Λ/8 ≤ log (k*μ)
  room : Room θ (2*θ*p) Λ μ U L H (L*U^2) r u E
  tests : ∀ c ≤ k, TestBounds c k k θ (2*θ*p) p Λ μ U L P H r u α E m n β
  rare : ∀ c : ℕ, c ≤ k → 4*(((Δ^(R+2+(R+2)) : ℕ):ℝ)+1)*
    boardError c θ (2*θ*p) p Λ μ U L P H r u α E m n β ≤ 1

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] {k N R Δ : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {parts : B → Finset V}
    {x : Cell B k V → ℝ} {d : Adjustment (Cell B k V) A} {J : Cell B k V → Finset A}
    {center : A → B} {θ Λ μ g E U L P H r u α m n β : ℝ}

theorem local_step (s : State G parts D x θ Λ μ g E N)
    (params : Parameters (2*(g+1)) Λ θ E N) (matching : CoverMatching G D)
    (ops : Operations G D x d J Λ g L U P)
    (loc : Located G D center R J) (cap : ∀ t, (closed G D t).card ≤ Δ)
    (num : NumericalStep k R Δ θ (survival θ N) Λ μ U L P H r u α E m n β) :
    ∃ D' y, Step G D D' x y k θ (survival θ N) Λ μ g E := by
  let p := survival θ N
  let τ := 2*θ*p
  let C := L*U^2
  obtain ⟨q,proposal,row_mass⟩ :=
    s.proposals params num.hk matching num.hμ.le num.theta num.cap num.load
  obtain ⟨b,trial⟩ := exists_trial d J ops.off ops.covered ops.rate ops.upper
    num.hU proposal.tau num.flags
  have caps := ops.caps s num.hL num.hU
  have h (t) : BoardBounds G D t x q d J b θ τ p Λ μ U L P C :=
    ⟨proposal,caps,trial,params.survival_pos N,params.survival_le N,
      num.hμ,params.lambda_pos.le,lt_of_lt_of_le zero_lt_one num.hU,num.hL,num.hP,
      fun i => (s.cells i).1,fun i => (s.weight_cap num.hμ.le i).trans num.small,
      ops.count t,ops.weight,s.row_cap params,s.col_cap params⟩
  have card (t) : (D t).rows.card ≤ k :=
    (card_le_univ _).trans (le_of_eq (Fintype.card_fin k))
  have tests (t) := num.tests _ (card t)
  refine one_step s.safe h row_mass tests loc cap (fun t => num.rare _ (card t))
    rfl num.penalty num.entropy ops.budget ?_ ?_
  · intro t i hi
    exact ((h t).row_site hi).line_room (tests t).hK num.hU (tests t).hH
      (tests t).hlog caps.nonneg num.room
  intro t i hi
  exact ((h t).col_site hi).line_room (tests t).hK num.hU (tests t).hH
    (tests t).hlog caps.nonneg num.room

end
end CliqueFreePacking.Drift
