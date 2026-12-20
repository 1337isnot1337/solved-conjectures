import Conjectures.CliqueFreePackingLevels

/-!
# Price and neighborhood bounds on a dyadic level

Rescale the vertex prices and the entire pair matrix, retaining
entries on original edges even when those edges have been
deleted. The resulting matrix dominates each retained edge.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B}
    {A Λ b η : ℝ} {i j : I}

def scaled (H : SimpleGraph I) (w x y : I → ℝ) (b : ℝ) : Sparse.Price I where
  entropy i := (prices H w x y).entropy i / b
  support i := (prices H w x y).support i / b
  pair i j := (prices H w x y).pair i j / b

theorem scaled_tests {U : Finset I} {M : ℝ} (hb : 0 < b)
    (test : (prices H w x y).tested U M) : (scaled H w x y b).tested U M := by
  intro J sub m hm
  have d := div_nonneg (test J sub m hm) hb.le
  simpa only [Sparse.Price.singles,Sparse.Price.pairs,scaled,add_div,sum_div,div_right_comm _ 2 b,
    mul_div_right_comm] using d

theorem Good.capped_of_le (good : Good w x y i) (hb : 0 < b) (H : SimpleGraph I)
    (cap : x i*w i ≤ η*b*rescale w x b i) :
    (scaled H w x y b).capped (rescale w x b) η i := by
  unfold Good at good
  simp only [Sparse.Price.capped,scaled,prices,div_le_iff₀ hb]
  constructor <;> linarith only [good,cap]

theorem Good.capped (good : Good w x y i) (hb : 0 < b) (hw : 0 < w i) (H : SimpleGraph I) :
    (scaled H w x y b).capped (rescale w x b) 2 i :=
  good.capped_of_le hb H (rescale_price hb hw x)

theorem Good.small (good : Good w x y i) (hb : 0 < b) (hw : 0 < w i) (H : SimpleGraph I)
    (he : 0 ≤ η) (h : x i ≤ η*b) :
    (scaled H w x y b).capped (rescale w x b) η i :=
  good.capped_of_le hb H ((mul_le_mul_of_nonneg_right h hw.le).trans
    (mul_le_mul_of_nonneg_left (rescale_ge hb hw x) (mul_nonneg he hb.le)))

theorem pair_upper (hb : 0 < b) (hw : ∀ i, 0 < w i) (x : I → ℝ) (i j : I) :
    (x i+x j)*w i*w j/b ≤ 4*rescale w x b i*rescale w x b j := by
  have h (u v : I) : x u*w u*w v ≤ 2*b*rescale w x b u*rescale w x b v := by
    have := (hw u).trans_le (rescale_ge hb (hw u) x)
    exact mul_le_mul (rescale_price hb (hw u) x) (rescale_ge hb (hw v) x)
      (hw v).le (by positivity)
  rw [div_le_iff₀ hb]
  linarith only [h i j,h j i]

theorem pair_lower (hb : 0 < b) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (both : agree b x i j) :
    rescale w x b i*rescale w x b j ≤ (x i+x j)*w i*w j/b := by
  have pos := mul_pos (hw i) (hw j)
  by_cases hi : 2*b ≤ x i
  · have hj := both.2.resolve_left (not_lt_of_ge hi)
    rw [rescale,ite_eq_left hi,rescale,ite_eq_right (not_le_of_gt hj),div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hb.le
    linarith only [mul_nonneg (hx j) pos.le]
  rw [rescale,ite_eq_right hi]
  by_cases hj : 2*b ≤ x j
  · rw [rescale,ite_eq_left hj,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hb.le
    linarith only [mul_nonneg (hx i) pos.le]
  rw [rescale,ite_eq_right hj,le_div_iff₀ hb]
  have h : b ≤ x i+x j := by rcases both.1 with h|h <;> linarith [hx i,hx j]
  linarith only [mul_le_mul_of_nonneg_right h pos.le]

theorem scaled_between (hb : 0 < b) (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 ≤ x i)
    (H : SimpleGraph I) (y : I → ℝ) (i j : I) :
    (scaled H w x y b).between H (level H w x y b) (rescale w x b) i j := by
  unfold Sparse.Price.between
  simp only [scaled,prices]
  by_cases e : H.Adj i j
  · rw [ite_eq_left e,ite_eq_left e]
    refine ⟨?_,pair_upper hb hw x i j⟩
    split
    next a => exact pair_lower hb hw hx a.2.2.2
    have := hw i
    have := hw j
    have := hx i
    have := hx j
    positivity
  have e' : ¬ (level H w x y b).Adj i j := fun h => e h.1
  simp [e,e']

variable [Fintype I]

theorem level_neighbors (H : SimpleGraph I) (w x y : I → ℝ) (b : ℝ) (i : I) :
    neighbors (level H w x y b) i ⊆ neighbors H i :=
  fun _ hj => adjacent.mpr (adjacent.mp hj).1

variable [DecidableEq I]

theorem Valid.scaled_load (valid : Valid H part w A Λ x y) (ha : 0 ≤ A)
    (hl : 1 ≤ Λ) (hb : 0 < b) (hw : ∀ i, 0 < w i ∧ w i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (load_le : ∀ i, load (neighbors H) w i ≤ Λ) (i : I) :
    load (neighbors (level H w x y b)) (rescale w x b) i ≤ exp (log (8*Λ)) := by
  have h0 : 0 < Λ := by linarith
  rw [exp_log (by positivity)]
  have sub := level_neighbors H w x y b i
  have lo : (∑ j ∈ neighbors (level H w x y b) i, w j) ≤ Λ :=
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hw j).1.le)).trans (load_le i)
  have force (j : I) (hj : j ∈ neighbors (level H w x y b) i) :
      Good w x y i ∧ agree b x i j := ⟨(adjacent.mp hj).2.1,(adjacent.mp hj).2.2.2⟩
  by_cases good : Good w x y i
  · by_cases hi : 2*b ≤ x i
    · have eq (j : I) (hj : j ∈ neighbors (level H w x y b) i) :
          rescale w x b j = w j :=
        ite_eq_right (not_le_of_gt ((force j hj).2.2.resolve_left (not_lt_of_ge hi)))
      rw [load,sum_congr rfl eq]
      linarith
    have hp := valid.drop ha i (hw i).2
    have si : 0 ≤ load (neighbors H) w i := sum_nonneg fun j _ => (hw j).1.le
    have unit := (hw i).1
    have pay : (∑ j ∈ neighbors H i, x j*w j)/b ≤ 4*Λ := by
      rw [div_le_iff₀ hb]
      apply le_of_mul_le_mul_left _ unit
      have bound := mul_le_mul_of_nonneg_right (le_of_not_ge hi) unit.le
      unfold Good at good
      linarith only [hp,good,bound,mul_nonneg (mul_nonneg (hx i) unit.le) si,
        mul_le_mul_of_nonneg_left bound h0.le,
        mul_le_mul_of_nonneg_right hl (mul_pos hb unit).le]
    have pay' : ∑ j ∈ neighbors (level H w x y b) i, x j*w j/b ≤ 4*Λ := by
      rw [← sum_div]
      exact (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub
        (fun j _ _ => mul_nonneg (hx j) (hw j).1.le)) hb.le).trans pay
    refine le_trans (b:=∑ j ∈ neighbors (level H w x y b) i, (w j + x j*w j/b)) ?_ ?_
    · refine sum_le_sum fun j _ => ?_
      have := (hw j).1
      have := hx j
      unfold rescale
      split
      · exact le_add_of_nonneg_left (hw j).1.le
      exact le_add_of_nonneg_right (by positivity)
    rw [sum_add_distrib]
    linarith
  have e : neighbors (level H w x y b) i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj => good (force j hj).1
  rw [load,e,sum_empty]
  positivity

end Dual

end
end CliqueFreePacking.Drift
