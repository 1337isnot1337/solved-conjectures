import Conjectures.CliqueFreePackingDescent

/-!
# The cross estimate for deleting low-priced neighbors

The neighborhood of a vertex meets each part at most once.
The additive error in the cross estimate is absorbed using
a trivial quadratic bound when the neighborhood is small.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B V : Type} {H : SimpleGraph I} {G : SimpleGraph V} {S D : Finset V}
    {w x y : I → ℝ} {q : V → ℝ} {part : I → B}
    {Λ l : ℝ} {t : ℤ} {r : ℕ}

theorem cross_product (G : SimpleGraph V) (hq : ∀ i, 0 ≤ q i) (S D : Finset V) :
    Sparse.cross G q S D ≤ (∑ i ∈ S, q i)*(∑ j ∈ D, q j) := by
  rw [Sparse.cross,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Sparse.row,mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (hq i) (hq j)

theorem error_small (hl : 32 ≤ l) : exp (-3*l) ≤ (1/l^2)^2 := by
  have hp : 0 < l := by linarith
  have low : l ≤ exp (l/2) := by
    rw [← log_le_iff_le_exp hp]
    have eq := log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0)
    linarith [log_le_sub_one_of_pos (show 0 < l/2 by positivity),
      log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [neg_mul,exp_neg,← one_div,div_pow,one_pow,← pow_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine (pow_le_pow_left₀ hp.le low _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith

def deletionFee (r : ℕ) (l : ℝ) := (2*Sparse.factor r + 1)/l^2

theorem absorb {m s d : ℝ} (hl : 32 ≤ l) (hd : 0 ≤ d) (hs : s ≤ d) (pair : m ≤ s*d)
    (small : m ≤ 2*Sparse.factor r*(1/l^4)*l*s + exp (-3*l)) :
    m ≤ deletionFee r l*d := by
  have hp : 0 < l := by linarith
  have hf := Sparse.factor_pos r
  unfold deletionFee
  by_cases tiny : d ≤ 1/l^2
  · refine pair.trans (mul_le_mul_of_nonneg_right (hs.trans (tiny.trans ?_)) hd)
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have e := (error_small hl).trans (show (1/l^2)^2 ≤ 1/l^2*d by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge tiny) (by positivity))
  have a : 2*Sparse.factor r*(1/l^4)*l ≤ 2*Sparse.factor r/l^2 := by
    field_simp
    linarith
  have b := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*Sparse.factor r*(1/l^4)*l by positivity)
  rw [add_div,add_mul]
  linarith only [small,e,b,mul_le_mul_of_nonneg_right a hd]

theorem neighbor_scope [Fintype V] [DecidableEq V] {p : V → B}
    (mat : PartMatching G p) (u : V) (Λ : ℝ) : Scope G p Λ (neighbors G u) where
  near := by
    refine ⟨u,fun v hv => ?_⟩
    rw [radius]
    exact reach_next.mpr ⟨u,closed_adjacent.mpr (.inr (adjacent.mp hv).symm),
      reach_self (fun _ => closed_adjacent.mpr (.inl rfl)) _ _⟩
  count b := by
    refine le_trans ?_ (cap_one Λ)
    rw [Nat.cast_le_one]
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨a,c⟩ := mem_filter.mp hi
    obtain ⟨d,e⟩ := mem_filter.mp hj
    exact mat u i j (adjacent.mp a) (adjacent.mp d) (c.trans e.symm)

namespace Split
variable (s : Split H w x y t)

def smallPrice (l : ℝ) (i : s.V) := x (s.proj i) < 1/l^4*dyadic t

def poor (l : ℝ) (u : s.V) := (neighbors s.G u).filter (s.smallPrice l)

theorem neighbor_good {u v : s.V} (e : v ∈ neighbors s.G u) : Good w x y (s.proj v) :=
  (s.edge.map u v (adjacent.mp e)).2.2.1

variable [Fintype I]

theorem poor_cross (data : LevelData H part w x y r Λ) (hl : 32 ≤ l)
    (hl' : l ≤ log (8*Λ)) (cap : s.size l) (u : s.V) :
    Sparse.cross s.G s.q (s.poor l u) (neighbors s.G u) ≤ deletionFee r l*s.degree u := by
  have hw := fun i => (data.weight i).1
  have hq := fun i => (s.q_pos hw i).le
  have sub : s.poor l u ⊆ neighbors s.G u := filter_subset _ _
  have hs : (∑ i ∈ s.poor l u, s.q i) ≤ s.degree u :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hq i)
  have hp : 0 < l := by linarith
  have hi : l ≤ 20*(log (8*Λ))^2 := by nlinarith
  have sm : 1/l^4 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < l^4)]
    linarith [one_le_pow₀ (show 1 ≤ l by linarith) (n:=4)]
  refine absorb hl (s.degree_nonneg hw u) hs (cross_product s.G hq _ _) ?_
  refine data.cross (dyadic_pos t) s.G s.proj s.edge _ _ l (1/l^4) ?_ ?_ hl hi
    (by positivity) sm (hs.trans (cap u)) (cap u) ?_
  · rw [union_eq_right.mpr sub]
    exact neighbor_scope (s.original.matching data.matching) u Λ
  · rw [union_eq_right.mpr sub]
    exact fun _ hi => s.neighbor_good hi
  intro i hi
  exact .inr (show x (s.proj i) < 1/l^4*dyadic t from (mem_filter.mp hi).2).le

end Split
end Dual

end
end CliqueFreePacking.Drift
