import Conjectures.CliqueFreePackingSurvival

/-!
# The two resource recurrences on the next board

A good sample on a surviving resource gives both recurrences with
explicit error terms. The test sums use the old support. Discarding
zero entries from the sums changes neither mass nor score.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {A B V J F : Type} [Fintype B] [Fintype V] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B} {ω : Cell B k V → Bool}
    {q x : Cell B k V → ℝ} {M : Cell B k V → (A → Bool) → ℝ}
    {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}
    {v : A → ℝ} {z : A → Bool} {p θ τ Λ μ K L H r u : ℝ}

private theorem transfer {y : Cell B k V → ℝ}
    (hy : ∀ i, 0 ≤ y i)
    (keep : ∀ i, i ∈ support (advance G D ω (fun a => 0 < y a)) i.1 ↔ 0 < y i)
    (f : Cell B k V → J) (a : J) (h : Cell B k V → ℝ)
    (zero : ∀ i, y i = 0 → h i = 0) :
    ∑ i ∈ resource (support (advance G D ω (fun b => 0 < y b)) t) f a, h i =
    ∑ i ∈ resource (support D t) f a, h i := by
  refine sum_subset (fun i hi => resource_iff.mpr
    ⟨advance_subset _ _ _ _ _ (resource_iff.mp hi).1,(resource_iff.mp hi).2⟩) ?_
  intro i hi hn
  refine zero i (le_antisymm (le_of_not_gt fun hp => hn ?_) (hy i))
  obtain ⟨hi,he⟩ := resource_iff.mp hi
  have hk := (keep i).mpr hp
  rw [(supported_iff.mp hi).1] at hk
  exact resource_iff.mpr ⟨hk,he⟩

variable [Fintype A] [Fintype F] [DecidableEq A] [DecidableEq B]
    {d : Adjustment (Cell B k V) F} {e f g W Y S E C : ℝ}

theorem resourceGood.step (good : resourceGood G D R T v q x M K θ p Λ r u z ω)
    (s : Site G D t R T q x θ τ p μ Λ) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (hK : 0 < K) (hL : 0 ≤ L) (hH : 0 ≤ H) (hlog : log (K*(16*L*μ)) ≤ H)
    (alive : Survives G D R T ω) (proj : Cell B k V → J) (a : J)
    (eq : R = resource (support D t) proj a)
    (caps : StepCaps G D d x Λ μ C) (mom : Moments d τ e f (law v) M) (hf : 0 ≤ f)
    (hτ : τ = 2*θ*p) (hΛ : 1+Λ/8 ≤ Λ) (hμ : 0 < μ) (high : 1+Λ/8 ≤ log (K*μ))
    (budget : ∀ i ∈ R, d.Budget (boardNeighbors G D) x Λ g i)
    (hW : W = p*∑ i ∈ R, x i)
    (hY : Y = p*∑ i ∈ R, x i * load (boardNeighbors G D) x i)
    (hS : S = Y + p*∑ i ∈ R, entropy K (x i))
    (mass_error : 2*θ^2*W + massError L r u ≤ E)
    (score_error : Y*pairLimit θ τ Λ μ C f +
      (W*feeLimit θ τ Λ C e + 2*θ^2*(S-Y)) + (Λ/8)*(2*θ^2*W) + scoreError L Λ H r u ≤ E) :
    let y := updated G D q x M θ z ω
    let y' := prune (boardNeighbors G D) μ Λ y
    let D' := advance G D ω (fun i => 0 < y' i)
    let R' := resource (support D' t) proj a
    let W' := mass (p*(1-θ)) R' y'
    W' ≤ W + E ∧
    score K (p*(1-θ)) (boardNeighbors G D') R' y' + (Λ/8)*(W-W') ≤
      S + 2*(g+1)*θ*p*Y + 2*θ*W + E := by
  intro y y' D' R' W'
  have hy (i) : 0 ≤ y i := (updated_bounds s.proposals (fun i z => (hm i z).1) z ω i).1
  have hy' (i) : 0 ≤ y' i := (prune_le hy i).1
  have keep := pruned_support G D q x M θ μ Λ z ω
  have mass_eq : W' = mass (p*(1-θ)) R y' := by
    rw [eq]
    exact congrArg (p*(1-θ) * ·) (transfer (t:=t) hy' keep proj a y' fun _ h => h)
  have score_eq : score K (p*(1-θ)) (boardNeighbors G D') R' y' =
      score K (p*(1-θ)) (boardNeighbors G D') R y' := by
    rw [eq]
    unfold score
    refine congrArg (p*(1-θ) * ·) (transfer (t:=t) hy' keep proj a _ ?_)
    intro i hi
    rw [hi,zero_mul,add_zero]
    exact ite_eq_left (one_div_pos.mpr hK).le
  rw [mass_eq,score_eq]
  obtain ⟨restore,realize⟩ := good.updated_estimates s hm hK hL hH hlog alive
  exact step_after_pruning s.proposals caps s.other mom hf s.hp hτ hΛ hK budget hW hY hS
    hy (advance_neighbors G D ω (fun i => 0 < y' i)) hμ high restore realize mass_error score_error

end
end CliqueFreePacking.Drift
