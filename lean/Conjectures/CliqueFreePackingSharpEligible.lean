import Conjectures.CliqueFreePackingSharpProposal
import Conjectures.CliqueFreePackingSharpGrowth

/-! Skipping grouped cells costs at most four times θ times their
normalized weight on the active line. For the idle product use the
sharper pointwise estimate to keep its dependence on p. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {y q : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {η p θ R μ : ℝ} {b : B} {z : Fin k ⊕ V} {i : Cell B k V}

variable [DecidableEq B] [DecidableEq V]

theorem Plan.lost (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hη : 0 < η) (hs : η ≤ 1/30)
    (ht : 0 ≤ θ) (G : Finset (Cell B k V)) (hz : z ∈ sites D b) :
    θ - rateAt (propose y θ G) D b z ≤
      4*θ*tally D f b z (fun i => if i ∈ G then 1 else 0) := by
  have e : θ = ∑ i ∈ line D b z, θ * y i := by rw [← mul_sum,h.unit b z hz,mul_one]
  rw [rateAt,tally,mul_sum]
  conv_lhs => lhs; rw [e]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ G
  · rw [propose_skip _ _ hi,ite_eq_left hi,mul_one,sub_zero]
    exact (mul_le_mul_of_nonneg_left (h.line_entry a hp hη hs hz i) ht).trans_eq (by ring)
  simp [propose,hi]

private theorem total_sharp (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hη : 0 < η) (hs : η ≤ 1/30) (ht : 0 ≤ θ)
    (hr : ∀ i, mass f.x (N i) ≤ R) (G : Finset (Cell B k V)) (i : Cell B k V) :
    (∑ j ∈ N i, propose y θ G j) ≤ ((1+η/100)^2)/(1-η)*R*(θ*p) := by
  refine (sum_le_sum (s:=N i) fun j _ => (h.propose_bounds ht G j).2.trans
    (mul_le_mul_of_nonneg_left (h.pointwise a hp hη hs j) ht)).trans ?_
  rw [← mul_sum,← mul_sum]
  have he : 0 < 1-η := by linarith only [hs]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr i) (by positivity : 0 ≤ ((1+η/100)^2)/(1-η)*p))
    ht).trans_eq (by ring)

theorem Plan.idle (h : Plan D f p η y) (a : Live D f p η) (hp : 0 < p)
    (hη : 0 < η) (hs : η ≤ 1/30) (hR : 0 ≤ R)
    (hsmall : 5*θ*R ≤ η/10) (hr : ∀ i, mass f.x (N i) ≤ R)
    (hp1 : p ≤ 1) (rare : Rare N (propose y θ G) D θ) (i : Cell B k V) :
    1 ≤ idleMass (propose y θ G) (N i) * Real.exp (cost η R*(θ*p)) :=
  idle_growth hη hs hR rare.pos hp.le rare.nonneg (fun j => (rare.lt_one j).le)
    (h.propose_total a hp hp1 hη hs rare.pos hsmall hr G i)
    (total_sharp h a hp hη hs rare.pos hr G i)

end
end CliqueFreePacking.Sharp
