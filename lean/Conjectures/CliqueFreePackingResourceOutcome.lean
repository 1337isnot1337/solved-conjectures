import Conjectures.CliqueFreePackingResourceFailure

/-!
# Restored estimates on a good sample

The difference of the penalized scores is controlled around the
joint mean. The restored mass can only increase, so the penalty
requires no additional restoration charge.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

private theorem mean_linear {Ω : Type} [Fintype Ω] (w Y H W : Ω → ℝ) (b : ℝ) :
    mean w (fun z => Y z + H z + b*(0-W z)) =
      mean w Y + mean w H + b*(0-mean w W) := by
  simp only [mean,zero_sub,mul_neg,mul_add,sum_add_distrib,sum_neg_distrib,mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem joint_linear {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] (w : Ω → ℝ) (v : Ξ → ℝ)
    (Y H W : Ω → Ξ → ℝ) (b : ℝ) :
    jointMean w v (fun z ω => Y z ω + H z ω + b*(0-W z ω)) =
      jointMean w v Y + jointMean w v H + b*(0-jointMean w v W) := by
  unfold jointMean
  simp only [mean_linear]

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {q x : Cell B k V → ℝ} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)}
    {M : Cell B k V → (A → Bool) → ℝ} {v : A → ℝ}
    {z : A → Bool} {ω : Cell B k V → Bool}
    {p θ τ Λ μ K L H r u : ℝ}

def massError (L r u : ℝ) := r + 8*L*u

def scoreError (L Λ H r u : ℝ) := r + (128*L^2*(Λ+1)+16*L*H)*u

theorem resourceGood.outcome (good : resourceGood G D R T v q x M K θ p Λ r u z ω)
    (s : Site G D t R T q x θ τ p μ Λ) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (hK : 0 < K) (hL : 0 ≤ L) (hH : 0 ≤ H) (hlog : log (K*(16*L*μ)) ≤ H) :
    let N := boardNeighbors G D
    let test := held (accepted G D ω)
    let W' := firstTotal R T (massCoefficient N q x M θ p z ω) test
    let Y' := pairTotal R N T (rowSet D) (colSet D) (pairCoefficient N q x M θ p z ω) test
    let H' := firstTotal R T (feeCoefficient N q x M K θ p z ω) test
    let W := jointMean (law v) (law q) (massTest N T q x M θ p R)
    let Y := jointMean (law v) (law q) (pairTest G D T q x M θ p R)
    let F := jointMean (law v) (law q) (entropyTest N T q x M K θ p R)
    W' ≤ W + massError L r u ∧
    Y' + H' + Λ/8*(W-W') ≤ Y + F + scoreError L Λ H r u := by
  intro N test W' Y' H' W Y F
  let W₀ := massTest N T q x M θ p R z ω
  let Y₀ := pairTest G D T q x M θ p R z ω
  let F₀ := entropyTest N T q x M K θ p R z ω
  let c := rejectedCost (rivals G D) (influence R N T (both D) x p) ω
  have hΛ := s.hΛ
  obtain ⟨mw,ms⟩ := score_restore s.proposals s.other hm s.hp hK hL hΛ hH hlog s.hx s.cap
    (fun i hi => s.light i (s.active i hi)) z ω
  obtain ⟨hw,hs,hc⟩ := good
  have ew : W₀ - W ≤ r := (abs_le.mp hw).2
  have es := (abs_le.mp hs).2
  unfold scoreTest at es
  rw [joint_linear] at es
  change Y₀ + F₀ + Λ/8*(0-W₀) - (Y + F + Λ/8*(0-W)) ≤ r at es
  change W' ≤ W₀ + 8*L*c at mw
  change Y'+H'+Λ/8*(W₀-W') ≤ Y₀+F₀+(128*L^2*(Λ+1)+16*L*H)*c at ms
  change c ≤ u at hc
  constructor
  · unfold massError
    linarith only [mw,ew,mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*L by positivity)]
  unfold scoreError
  linarith only [ms,es,mul_le_mul_of_nonneg_left hc (show 0 ≤ 128*L^2*(Λ+1)+16*L*H by positivity)]

end
end CliqueFreePacking.Drift
