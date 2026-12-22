import Conjectures.PCFCoupleMGF

/-! Union bound for the prefixes just before each proposal in a
block. No factor involving the total number of vertices is needed. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

def priorSet (r : V → ℕ) (S : Finset V) (x : V) := S.filter fun y => r y < r x

def Forecast.excess (P : Forecast r W) (S : Finset V) (b : ℝ) (u : V → W) :=
  ∃ x ∈ S, (∑ y ∈ priorSet r S x, P.rate y u) + b < ((P.hits (priorSet r S x) u).card:ℝ)

variable {a : ℝ} {Q : ℕ}

variable [Fintype V]

theorem Forecast.excess_prob (P : Forecast r W) (inj : Function.Injective r)
    (ha : 0 < a) (small : a ≤ 1/100) (sz : S.card ≤ 2*Q) :
    prob (P.excess S (a*Q)) ≤ (2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  let e (x : V) (u : V → W) :=
    (∑ y ∈ priorSet r S x, P.rate y u) + a*Q < ((P.hits (priorSet r S x) u).card:ℝ)
  have step (x : V) : prob (e x) ≤ exp (-(a^2)*Q/10) := by
    have sub : priorSet r S x ⊆ S := filter_subset _ _
    have h : ((priorSet r S x).card:ℝ) ≤ 2*Q := by exact_mod_cast (card_le_card sub).trans sz
    refine (P.tail inj (priorSet r S x) (t:=a/4) (by positivity)
      (by linarith only [small]) (a*Q)).trans (exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),
      mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α:=ℝ) Q)]
  refine (prob_exists S e).trans ((sum_le_sum (s:=S) fun x _ => step x).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have b : (S.card:ℝ) ≤ 2*Q := by exact_mod_cast sz
  exact mul_le_mul_of_nonneg_right (by linarith only [b]) (exp_pos _).le

end
end PCF
