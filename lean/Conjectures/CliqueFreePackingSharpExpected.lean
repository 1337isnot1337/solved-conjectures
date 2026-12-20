import Conjectures.CliqueFreePackingSharpPenalty
import Conjectures.CliqueFreePackingSharpPressure

/-! Average the conditional load bound over the group multipliers.
The square estimate is used on neighborhoods, common neighborhoods
and singletons, so no independence of the multipliers is assumed. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V A S : Type} [Fintype B] [Fintype V] [Fintype A] [Fintype S]
    [DecidableEq B] [DecidableEq V] [DecidableEq A] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {q d : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {π : S → ℝ} {M mark : Cell B k V → (A → S) → ℝ} {a : Rates} {ε U : ℝ}
    {b : B} {z : Fin k ⊕ V} {i j : Cell B k V}

variable {μ r : ℝ}

structure VarianceData (N : Cell B k V → Finset (Cell B k V))
    (f : Weights B k V) (q : Cell B k V → ℝ) (G : Finset (Cell B k V))
    (a : Rates) (r μ : ℝ) : Prop where
  threshold : 0 ≤ a.R₀
  pos : 0 ≤ μ
  weight : ∀ j, f.x j ≤ μ
  dom : ∀ j, q j ≤ 5*a.θ*f.x j
  skip : ∀ j ∈ G, q j = 0
  residual : ∀ i, ∑ j ∈ univ \ G, f.x j * (mass f.x (N i ∩ N j))^2 ≤
    2*r^(7/4:ℝ) + 2*a.R^2*Sharp.load N f.x i G

def post (f : Weights B k V) (M : Cell B k V → (A → S) → ℝ)
    (σ : A → S) (i : Cell B k V) := f.x i * M i σ

namespace LocalData
variable (h : LocalData N D f q d G π M mark a ε U)
include h

theorem square_mean (i : Cell B k V) {J : Finset (Cell B k V)} (hj : J ⊆ N i) :
    mean (groupLaw π) (fun σ => M i σ * (mass (post f M σ) J)^2) ≤ 2*(mass f.x J)^2 :=
  h.moments.square i J hj

theorem singleton_mean (v : VarianceData N f q G a r μ) (i : Cell B k V) :
    mean (groupLaw π) (fun σ => M i σ * ∑ j ∈ N i, (post f M σ j)^2) ≤ 2*μ*a.R := by
  have he (j : Cell B k V) (hj : j ∈ N i) :
      mean (groupLaw π) (fun σ => M i σ * (post f M σ j)^2) ≤ 2*μ*f.x j := by
    have a := h.square_mean i (singleton_subset_iff.mpr hj)
    simp only [mass,sum_singleton] at a
    linarith only [a,mul_le_mul_of_nonneg_right (v.weight j) (h.pos j)]
  simp only [mul_sum,expect_sum]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.cap i) (mul_nonneg (by norm_num) v.pos)

theorem common_mean (v : VarianceData N f q G a r μ) (i : Cell B k V) :
    mean (groupLaw π) (fun σ => M i σ * ∑ j, q j * (mass (post f M σ) (N i ∩ N j))^2) ≤
    20*a.θ*r^(7/4:ℝ) + 20*a.θ*a.R^2*Sharp.load N f.x i G := by
  let m := fun j => mean (groupLaw π)
    (fun σ => M i σ * (q j * (mass (post f M σ) (N i ∩ N j))^2))
  have he (j : Cell B k V) : m j ≤ 10*a.θ*(f.x j * (mass f.x (N i ∩ N j))^2) := by
    have a₁ := h.square_mean i (J:=N i ∩ N j) inter_subset_left
    have a₂ := mul_le_mul_of_nonneg_left a₁ (h.rare.nonneg j)
    have a₃ := mul_le_mul_of_nonneg_right (v.dom j) (sq_nonneg (mass f.x (N i ∩ N j)))
    unfold m
    simp only [mul_left_comm (M i _) (q j),expect_scale]
    linarith only [a₂,a₃]
  have cut : ∑ j ∈ univ \ G, m j = ∑ j, m j := by
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have hg : j ∈ G := by simpa using hj
    simp [m,v.skip j hg,mean]
  simp only [mul_sum,expect_sum]
  change (∑ j, m j) ≤ _
  rw [← cut]
  refine (sum_le_sum fun j _ => he j).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (v.residual i) h.rare.pos]

end LocalData

def penaltyError (a : Rates) (r μ ε : ℝ) :=
  10*a.β*ε*a.R^2 + 196*a.θ^2*a.R^2 + 320*a.θ*r^(7/4:ℝ) + 64*a.θ*μ*a.R

def costAt (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M : Cell B k V → (A → S) → ℝ)
    (a : Rates) (z : Fin k ⊕ V) (i : Cell B k V) (ω : (A → S) × (Cell B k V → Bool)) :=
  M i ω.1 * (testFlag N q D z i ω.2 * penalty a.R₀ (flaggedLoad N q D (post f M ω.1) i ω.2))

namespace LocalData
variable (h : LocalData N D f q d G π M mark a ε U)
include h

theorem penalty_cell (v : VarianceData N f q G a r μ) (z : Fin k ⊕ V) (i : Cell B k V) :
    mean (trialLaw π q) (costAt N D f q M a z i) ≤
      penalty a.R₀ (mass f.x (N i)) + 10*a.α*a.R*d i +
      320*a.θ*a.R^2*Sharp.load N f.x i G + penaltyError a r μ ε := by
  let H := fun σ => mass (post f M σ) (N i)
  let X := fun σ => ∑ j, q j * (mass (post f M σ) (N i ∩ N j))^2
  let Y := fun σ => ∑ j ∈ N i, (post f M σ j)^2
  have hu : mean (groupLaw π) (fun σ => M i σ * penalty a.R₀ (H σ)) ≤
      penalty a.R₀ (mass f.x (N i)) + 10*a.α*a.R*d i + 10*a.β*ε*a.R^2 :=
    h.moments.upward i a.R₀ v.threshold
  have hs : mean (groupLaw π) (fun σ => M i σ * (H σ)^2) ≤ 2*a.R^2 :=
    (h.square_mean i (Subset.refl _)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mass_nonneg h.pos _) (h.cap i) 2) (by norm_num))
  rw [trialLaw_mean]
  calc
    _ ≤ mean (groupLaw π) (fun σ => M i σ * penalty a.R₀ (H σ) +
        98*a.θ^2*(M i σ * (H σ)^2) + 16*(M i σ * X σ) + 32*a.θ*(M i σ * Y σ)) := by
      refine expect_le _ h.moments.nn fun σ => ?_
      have hy (j : Cell B k V) : 0 ≤ post f M σ j :=
        mul_nonneg (h.pos j) (h.moments.bounds j σ).1
      have e := mul_le_mul_of_nonneg_left
        (h.rare.penalty_bound h.graph z i hy v.threshold) (h.moments.bounds i σ).1
      simp only [costAt,expect_scale]
      exact e.trans_eq (by unfold H X Y; ring)
    _ ≤ _ := by
      have hc := h.common_mean v i
      have hb := mul_le_mul_of_nonneg_left (h.singleton_mean v i) h.rare.pos
      simp only [expect_plus,expect_scale]
      unfold penaltyError X Y
      linarith only [hc,hb,hu,mul_le_mul_of_nonneg_left hs (sq_nonneg a.θ)]

end LocalData


omit [Fintype A] [Fintype S] [DecidableEq B] [DecidableEq V] [DecidableEq A] in
private theorem penalty_eq (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (M mark : Cell B k V → (A → S) → ℝ)
    (a : Rates) (b : B) (z : Fin k ⊕ V) (ω : (A → S) × (Cell B k V → Bool)) :
    (tests N D f q M mark a b z ω).Q =
      ∑ i ∈ line D b z, f.u b z i * costAt N D f q M a z i ω := by
  dsimp only [tests,provisional,retained,scores,costAt,testFlag,flaggedLoad,post,cellFlag]
  simp only [mul_assoc]

theorem LocalData.penalty_test (h : LocalData N D f q d G π M mark a ε U)
    (l : LineData D f b z) (v : VarianceData N f q G a r μ) (hr : 0 ≤ r) (he : 0 ≤ ε) :
    mean (trialLaw π q) (fun ω => (tests N D f q M mark a b z ω).Q) ≤
      tally D f b z (fun i => penalty a.R₀ (mass f.x (N i))) +
      10*a.α*a.R*tally D f b z d +
      320*a.θ*a.R^2*tally D f b z (fun i => Sharp.load N f.x i G) +
      2*penaltyError a r μ ε := by
  have hn : 0 ≤ penaltyError a r μ ε := by
    have := h.rare.pos
    have := h.rates.group
    have := h.rates.load
    have := v.pos
    unfold penaltyError
    positivity
  simp only [penalty_eq]
  rw [expect_tally (trialLaw π q) _ _ (costAt N D f q M a z)]
  have hu := sum_le_sum (s:=line D b z) (fun i hi =>
    mul_le_mul_of_nonneg_left (h.penalty_cell v z i) (l.pos i hi))
  have e (i : Cell B k V) : f.u b z i * (10*a.α*a.R*d i) =
      10*a.α*a.R * (f.u b z i * d i) := mul_left_comm _ _ _
  have e' (i : Cell B k V) : f.u b z i * (320*a.θ*a.R^2*Sharp.load N f.x i G) =
      320*a.θ*a.R^2 * (f.u b z i * Sharp.load N f.x i G) := mul_left_comm _ _ _
  simp only [mul_add,e,e',sum_add_distrib,← mul_sum,← sum_mul] at hu
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_right l.upper hn) _)

end
end CliqueFreePacking.Sharp
