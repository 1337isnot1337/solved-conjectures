import Conjectures.FastJLCap

/-! A product weight counts sparse integer grids without volume theory. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {T u : ℝ}

theorem word_count (cost : D → ℝ) (hc : (∑ b, exp (-cost b)) ≤ exp u)
    (S : Finset (I → D)) (hs : ∀ z ∈ S, (∑ i, cost (z i)) ≤ T) :
    (S.card:ℝ) ≤ exp (T+Fintype.card I*u) := by
  rw [exp_add,mul_comm,← div_le_iff₀ (exp_pos _)]
  rw [div_eq_mul_inv,← exp_neg]
  calc
    _ = ∑ _z ∈ S, exp (-T) := by simp
    _ ≤ ∑ z ∈ S, exp (-(∑ i, cost (z i))) :=
      sum_le_sum fun z hz => exp_le_exp.mpr (neg_le_neg (hs z hz))
    _ ≤ ∑ z : I → D, exp (-(∑ i, cost (z i))) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ = (∑ b, exp (-cost b)) ^ Fintype.card I := by
      simp_rw [← sum_neg_distrib,exp_sum]
      rw [← Fintype.prod_sum (fun (_ : I) (b : D) => exp (-cost b))]
      simp
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) hc _

abbrev Digit (k : ℕ) := Option (Bool × Fin (4*k+1))
def charge {k : ℕ} (L : ℝ) : Digit k → ℝ
  | none => 0
  | some (_,n) => L+n.val

theorem geom_half (m : ℕ) : (∑ j : Fin m, exp (-(j.val:ℝ))) ≤ 2 := by
  have h : exp (-1) ≤ (1:ℝ)/2 := by
    rw [exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith [add_one_le_exp (1:ℝ)]
  calc
    _ ≤ ∑ j : Fin m, ((1:ℝ)/2)^j.val := by
      refine sum_le_sum fun i _ => ?_
      apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le h i.val)
      rw [← exp_nat_mul,mul_neg_one]
    _ = ∑ i ∈ range m, ((1:ℝ)/2)^i := Fin.sum_univ_eq_sum_range _ _
    _ ≤ 2 := by
      have hg := geom_sum_mul ((1:ℝ)/2) m
      linarith [show 0 ≤ ((1:ℝ)/2)^m by positivity]

theorem digit_total (L : ℝ) (k : ℕ) :
    (∑ b : Digit k, exp (-charge L b)) ≤ exp (4*exp (-L)) := by
  simp only [Digit,Fintype.sum_option,charge,neg_zero,exp_zero,Fintype.sum_prod_type,
    Fintype.sum_bool,neg_add,exp_add,← mul_sum]
  have h := mul_le_mul_of_nonneg_left (geom_half (4*k+1)) (exp_pos (-L)).le
  linarith [add_one_le_exp (4*exp (-L))]

def budget (N k : ℕ) : ℝ := k*(8+log (N/(k:ℝ)))

theorem budget_pos {N k : ℕ} (hk : 0 < k) (h : k ≤ N) : 0 < budget N k := by
  have h₁ : 1 ≤ (N:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
  have hl := log_nonneg h₁
  unfold budget
  positivity

theorem code_bound {k : ℕ} (hk : 0 < k) (h : k ≤ Fintype.card I)
    (S : Finset (I → Digit k))
    (hs : ∀ z ∈ S, (∑ i, charge (log (Fintype.card I/(k:ℝ))) (z i)) ≤
      k*(4+log (Fintype.card I/(k:ℝ)))) :
    (S.card:ℝ) ≤ exp (budget (Fintype.card I) k) := by
  have hn : 0 < Fintype.card I := hk.trans_le h
  refine (word_count _ (digit_total _ _) S hs).trans_eq ?_
  rw [exp_neg,exp_log (by positivity)]
  unfold budget
  congr 1
  field_simp
  ring

end
end FastJL
