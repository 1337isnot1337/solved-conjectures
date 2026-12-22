import Conjectures.CliqueFreePackingResourceOutcome
import Conjectures.CliqueFreePackingPruning

/-!
# Actual normalized weights before pruning

Both resources of a cell must survive. On the resource being
tested, one of these two indicators is already one. This identifies
the restored tests with the mass and score of the updated weights.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I Ω : Type} {N : I → Finset I} {q x : I → ℝ} {M : I → Ω → ℝ}
    {K p θ : ℝ}

def normalized (N : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (θ : ℝ) (z : Ω) (ω : I → Bool) (i : I) :=
  x i * M i z * conflictFactor q (N i) ω / (1-θ)^2

private theorem mass_identity (ht : 1-θ ≠ 0) (z : Ω) (ω : I → Bool) (i : I) (a : ℝ) :
    p*(1-θ)*(normalized N q x M θ z ω i * a) =
      massCoefficient N q x M θ p z ω i * a := by
  unfold normalized massCoefficient
  field_simp

private theorem pair_identity (ht : 1-θ ≠ 0) (z : Ω) (ω : I → Bool) (i j : I) (a b c : ℝ) :
    p*(1-θ)*(normalized N q x M θ z ω i * a *
      (normalized N q x M θ z ω j * (b*c))) =
      pairCoefficient N q x M θ p z ω i j * a * b * c := by
  unfold normalized pairCoefficient
  field_simp

private theorem fee_identity (hK : 0 < K) (z : Ω) (ω : I → Bool)
    (i : I) (P : I → Prop) (S : Finset I) :
    p*(1-θ)*entropy K (normalized N q x M θ z ω i * held P S) =
      feeCoefficient N q x M K θ p z ω i * held P S := by
  have zero : entropy K 0 = 0 := ite_eq_left (one_div_pos.mpr hK).le
  unfold held
  split
  · rw [mul_one,mul_one]
    unfold normalized conflictFactor clear feeCoefficient
    split
    · congr 2
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    simp only [zero_div,mul_zero,zero]
  simp only [mul_zero,zero]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {q x : Cell B k V → ℝ} {M : Cell B k V → Ω → ℝ}
    {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}
    {z : Ω} {ω : Cell B k V → Bool}

def updated (G : SimpleGraph V) (D : B → Board k V)
    (q x : Cell B k V → ℝ) (M : Cell B k V → Ω → ℝ)
    (θ : ℝ) (z : Ω) (ω : Cell B k V → Bool) (i : Cell B k V) :=
  let test := held (accepted G D ω)
  if i ∈ support D i.1 then
    normalized (boardNeighbors G D) q x M θ z ω i * (test (rowSet D i)*test (colSet D i))
  else 0

def Survives (G : SimpleGraph V) (D : B → Board k V)
    (R : Finset (Cell B k V)) (T : Cell B k V → Finset (Cell B k V))
    (ω : Cell B k V → Bool) :=
  let test := held (accepted G D ω)
  ∀ i ∈ R, test (rowSet D i) * test (colSet D i) = test (T i)

theorem updated_tests (ht : 1-θ ≠ 0) (hK : 0 < K)
    (active : ∀ i ∈ R, i ∈ support D i.1) (alive : Survives G D R T ω)
    (q x : Cell B k V → ℝ) (M : Cell B k V → Ω → ℝ) (p : ℝ) (z : Ω) :
    let N := boardNeighbors G D
    let test := held (accepted G D ω)
    let y := updated G D q x M θ z ω
    mass (p*(1-θ)) R y = firstTotal R T (massCoefficient N q x M θ p z ω) test ∧
    score K (p*(1-θ)) N R y =
      pairTotal R N T (rowSet D) (colSet D) (pairCoefficient N q x M θ p z ω) test +
      firstTotal R T (feeCoefficient N q x M K θ p z ω) test := by
  intro N test y
  have first (i) (hi : i ∈ R) : y i = normalized N q x M θ z ω i * test (T i) := by
    unfold y updated
    rw [ite_eq_left (active i hi),alive i hi]
  constructor
  · rw [mass,mul_sum,firstTotal]
    refine sum_congr rfl fun i hi => ?_
    rw [first i hi]
    exact mass_identity ht _ _ _ _
  rw [score,sum_add_distrib,mul_add,add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_sum,pairTotal]
    refine sum_congr rfl fun i hi => ?_
    rw [load,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [first i hi]
    have second : y j = normalized N q x M θ z ω j * (test (rowSet D j)*test (colSet D j)) :=
      ite_eq_left (neighbor_mem hj)
    rw [second]
    exact pair_identity ht _ _ _ _ _ _ _
  rw [mul_sum,firstTotal]
  refine sum_congr rfl fun i hi => ?_
  rw [first i hi]
  exact fee_identity hK _ _ _ _ _

private theorem held_unit {P : I → Prop} {S : Finset I} :
    0 ≤ held P S ∧ held P S ≤ 1 := by
  unfold held
  split <;> norm_num

theorem updated_bounds {τ : ℝ} (h : ProposalBounds G D x q θ τ)
    (hm : ∀ i z, 0 ≤ M i z) (z : Ω) (ω : Cell B k V → Bool) (i : Cell B k V) :
    0 ≤ updated G D q x M θ z ω i ∧
    (i ∈ support D i.1 → updated G D q x M θ z ω i ≤
      normalized (boardNeighbors G D) q x M θ z ω i) := by
  unfold updated
  split
  next hi =>
    have hn := (factor_range h.q_nonneg h.q_lt (light_proposals h hi) ω).1
    have hw : 0 ≤ normalized (boardNeighbors G D) q x M θ z ω i :=
      div_nonneg (mul_nonneg (mul_nonneg (h.positive i hi).le (hm i z)) hn) (sq_nonneg _)
    exact ⟨mul_nonneg hw (mul_nonneg held_unit.1 held_unit.1),
      fun _ => mul_le_of_le_one_right hw
        ((mul_le_of_le_one_right held_unit.1 held_unit.2).trans held_unit.2)⟩
  next hi => exact ⟨le_rfl,fun e => False.elim (hi e)⟩

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {M : Cell B k V → (A → Bool) → ℝ} {v : A → ℝ} {z : A → Bool}
    {τ μ Λ L H r u : ℝ} {t : B}

theorem resourceGood.updated_estimates (good : resourceGood G D R T v q x M K θ p Λ r u z ω)
    (s : Site G D t R T q x θ τ p μ Λ) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (hK : 0 < K) (hL : 0 ≤ L) (hH : 0 ≤ H) (hlog : log (K*(16*L*μ)) ≤ H)
    (alive : Survives G D R T ω) :
    let N := boardNeighbors G D
    let y := updated G D q x M θ z ω
    let W := jointMean (law v) (law q) (massTest N T q x M θ p R)
    let Y := jointMean (law v) (law q) (pairTest G D T q x M θ p R)
    let F := jointMean (law v) (law q) (entropyTest N T q x M K θ p R)
    mass (p*(1-θ)) R y ≤ W + massError L r u ∧
    score K (p*(1-θ)) N R y + Λ/8*(W-mass (p*(1-θ)) R y) ≤ Y + F + scoreError L Λ H r u := by
  intro N y W Y F
  have ht : 1-θ ≠ 0 := by linarith only [s.proposals.small]
  obtain ⟨hmass,hscore⟩ := updated_tests ht hK s.active alive q x M p z
  unfold y
  rw [hmass,hscore]
  exact good.outcome s hm hK hL hH hlog

end
end CliqueFreePacking.Drift
