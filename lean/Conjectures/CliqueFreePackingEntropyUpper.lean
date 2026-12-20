import Conjectures.CliqueFreePackingExceptional

/-!
# Relative entropy of the final walk rows

On a set of weight at most L the contribution to row entropy
is at most one plus the row probability of that set times log L.
Apply this first on the expanded set and then on its complement.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ} {l : ℝ} {i j : V}
    {K : V → V → V → ℝ}

private theorem entropy_atom {p q L : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hl : 0 < L) :
    p*log (q/p) ≤ p*log L + q/L := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,zero_add]
    positivity
  have e := log_le_self (show 0 ≤ q/p/L by positivity)
  rw [log_div (by positivity) hl.ne'] at e
  have d := mul_le_mul_of_nonneg_left e h.le
  rw [← mul_div_assoc,mul_div_cancel₀ _ h.ne'] at d
  linarith only [d]

theorem entropy_on (hq : ∀ z, 0 < q z) (rows : Stochastic K)
    (trap : Trapped G K) (adj : G.Adj i j)
    (D : Finset V) {L : ℝ} (hl : 0 < L) (cap : intoSet G q D i ≤ L) :
    ∑ z ∈ D, K i j z * log (q z / K i j z) ≤
      (∑ z ∈ D, K i j z)*log L + 1 := by
  have avg := (div_le_one hl).mpr cap
  refine le_trans ?_ (add_le_add_right avg _)
  rw [intoSet,Sparse.block,sum_filter,sum_div,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases e : G.Adj i z
  · rw [ite_eq_left e]
    exact entropy_atom (rows.nonneg i j z) (hq z) hl
  simp [trap i j z adj e,e]

namespace Regular
variable (reg : Regular G q l)
include reg

theorem entropy_all (adj : G.Adj i j) (cap : load (neighbors G) q i ≤ exp l) (n : ℕ) :
    rowEntropy q (walk G q n i j) ≤ l+1 := by
  have e := entropy_on reg.weight (reg.walk_rows n) (walk_trapped G q n) adj univ
    (exp_pos l) ((into_le_load reg.weight G _ i).trans cap)
  rw [(reg.walk_rows n).unit,one_mul,log_exp] at e
  exact e

theorem entropy_small (adj : G.Adj i j) (cap : load (neighbors G) q i ≤ exp l)
    (hl : 32 ≤ l) (small : i ∉ exceptional G q l j) :
    rowEntropy q (walk G q ⌈l⌉₊ i j) ≤ 12*log l := by
  let D := expand G q l j ⌈l⌉₊
  let K := walk G q ⌈l⌉₊
  have hp := reg.positive
  have rows := reg.walk_rows ⌈l⌉₊
  have trap := walk_trapped G q ⌈l⌉₊
  have low : intoSet G q D i ≤ l^8 :=
    le_of_not_gt fun h => small (mem_filter.mpr ⟨adjacent.mpr adj.symm,h⟩)
  have inside := entropy_on reg.weight rows trap adj D (by positivity : 0 < l^8) low
  have outside := entropy_on reg.weight rows trap adj Dᶜ (exp_pos l)
    ((into_le_load reg.weight G _ i).trans cap)
  have m : (∑ z ∈ D, K i j z) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => rows.nonneg i j z)).trans_eq
      (rows.unit i j)
  have leak : (∑ z ∈ Dᶜ, K i j z)*l ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right (reg.leakage adj cap ⌈l⌉₊) hp.le).trans ?_
    have c : (⌈l⌉₊ : ℝ) ≤ 2*l := by linarith [Nat.ceil_lt_add_one hp.le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity)) hp.le).trans ?_
    field_simp
    nlinarith
  rw [log_pow] at inside
  push_cast at inside
  rw [log_exp] at outside
  rw [rowEntropy,← sum_add_sum_compl D]
  unfold K at m leak
  have h := log_one_le hl
  linarith only [inside,outside,leak,h,mul_le_mul_of_nonneg_right m (zero_le_one.trans h)]

end Regular
end Dual

end
end CliqueFreePacking.Drift
