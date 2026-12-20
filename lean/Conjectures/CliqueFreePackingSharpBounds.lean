import Conjectures.CliqueFreePackingSharpEvents
import Conjectures.CliqueFreePackingSharpTests
import Conjectures.CliqueFreePackingRejection

/-! Deviation and rejection errors for one statistic. The charge for
restoring resources may use the entire proposal oscillation bound. -/

namespace CliqueFreePacking.Sharp
open Finset Real Sampling Drift
open scoped Classical
noncomputable section

def cap (U μ : ℝ) := U^20*μ
def rate (U θ : ℝ) := U^20*θ
def competition (R θ : ℝ) := 2*θ+5*θ*R
def tailBase (U μ E : ℝ) := exp (-((E/20)^2/(4*cap U μ*(2*U^20+E/20))))
def miss (U μ E : ℝ) :=
  2*tailBase U μ E + 7*(exp (-(3-exp 1)*(E/20/4)*(1/cap U μ)/4) +
    exp (-(3-exp 1)*(E/20/8)*(1/cap U μ)/4))
def boardMiss (k U μ E : ℝ) :=
  (2*k*5+1)*miss U μ E + (k+1)^2*(2*(k^2*tailBase U μ E))

structure TailBounds (R U μ θ E : ℝ) : Prop where
  load : 0 ≤ R
  large : 10 ≤ U
  light : 0 < μ
  small : 0 ≤ θ
  low : θ ≤ 1
  err : 0 < E
  rare : competition R θ ≤ 1
  negligible : competition R θ * rate U θ ≤ E/20/32

variable {R U μ θ E : ℝ}

theorem TailBounds.cap_pos (h : TailBounds R U μ θ E) : 0 < cap U μ :=
  mul_pos (pow_pos (by linarith only [h.large]) _) h.light

theorem miss_nonneg (U μ E : ℝ) : 0 ≤ miss U μ E := by unfold miss tailBase; positivity

variable {A I S : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    [Fintype S] {p : S → ℝ} {q d : I → ℝ} {c : A → ℝ} {N : I → Finset I}

structure Charges (q : I → ℝ) (c : A → ℝ) (d : I → ℝ) (U μ θ : ℝ) : Prop where
  group : ∀ a, c a ≤ cap U μ
  flag : ∀ i, d i ≤ cap U μ
  total : ∑ a, c a ≤ U^20
  expected : ∑ i, q i*d i ≤ rate U θ

structure Rivals (N : I → Finset I) (q : I → ℝ) (R θ : ℝ) : Prop where
  loop : ∀ i, i ∉ N i
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  bound : ∀ i, ∑ j ∈ N i, q j ≤ competition R θ

theorem flag_prob (hs : ∑ s, p s = 1) (q : I → ℝ) (P : (I → Bool) → Prop)
    [DecidablePred P] :
    prob (trialLaw p q) (univ.filter fun u : Trial A I S => P u.2) =
      prob (law q) (univ.filter P) := by
  simp only [prob,sum_filter,Fintype.sum_prod_type,trialLaw,← mul_ite_zero,
    ← mul_sum,← sum_mul,groupLaw_sum hs,one_mul]

variable [Nonempty S] {f g : Trial A I S → ℝ}

theorem restored_tail (bounds : TailBounds R U μ θ E)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (rivals : Rivals N q R θ) (cost : Charges q c d U μ θ) (osc : Smooth c d f)
    (restore : ∀ u, |g u - f u| ≤ rejectedCost N d u.2) :
    prob (trialLaw p q) (univ.filter fun u => E/10 < |g u - mean (trialLaw p q) f|) ≤
      miss U μ E := by
  have hE : 0 < E/20 := by linarith only [bounds.err]
  have hU : 0 < U := by linarith only [bounds.large]
  have ht : 0 ≤ 1 / cap U μ := div_nonneg zero_le_one bounds.cap_pos.le
  have hd (i) : 0 ≤ d i := by
    obtain ⟨s⟩ := ‹Nonempty S›
    exact (abs_nonneg _).trans
      (osc.flag (fun _ => s) i (fun _ => false) (fun _ => false) fun _ _ => rfl)
  have nn : 0 ≤ competition R θ := by
    have := bounds.load
    have := bounds.small
    unfold competition
    positivity
  have sum : (∑ a, c a) + ∑ i, q i*d i ≤ 2*U^20 := by
    rw [two_mul]
    exact add_le_add cost.total (cost.expected.trans
      (mul_le_of_le_one_right (by positivity) bounds.low))
  have a := osc.concentration hp hs hq hq' bounds.cap_pos hE cost.group cost.flag sum
  have h₁ : 1/cap U μ*cap U μ ≤ 1 := (one_div_mul_cancel bounds.cap_pos.ne').le
  have h₂ := (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left bounds.cap_pos.le bounds.rare)
    ht).trans h₁
  have b := rejection_tail rivals.loop rivals.symm hq hq' hd cost.flag bounds.cap_pos.le
    rivals.bound nn cost.expected hE.le bounds.negligible ht h₁ h₂
  let X := univ.filter fun u => E/20 < |f u - mean (trialLaw p q) f|
  let Y := univ.filter fun u : Trial A I S => E/20 < rejectedCost N d u.2
  have sub : univ.filter (fun u => E/10 < |g u - mean (trialLaw p q) f|) ⊆ X ∪ Y := by
    intro u hu
    simp only [X,Y,mem_union,mem_filter,mem_univ,true_and]
    by_contra! bad
    linarith only [(mem_filter.mp hu).2,bad.1,bad.2,restore u,
      abs_sub_le (g u) (f u) (mean (trialLaw p q) f)]
  have nn' := trialLaw_nonneg (A:=A) hp hq hq'
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => nn' u)).trans ?_
  refine (le_add_of_nonneg_right (sum_nonneg (s:=X ∩ Y) fun u _ => nn' u)).trans ?_
  rw [sum_union_inter]
  exact add_le_add a ((flag_prob hs q (fun ω => E/20 < rejectedCost N d ω)).le.trans b)

end
end CliqueFreePacking.Sharp
