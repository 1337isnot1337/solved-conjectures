import Conjectures.CliqueFreePackingGraphRates

/-!
# Dual tests for drops and multipliers

A single drop controls the price of its neighborhood. A
multiplier with prescribed support yields the weighted entropy,
support and pair tests used in the local cross estimate.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I}
    {w x y m : I → ℝ} {part : I → B} {A Λ : ℝ} {U : Finset I}

theorem cap_one (Λ : ℝ) : 1 ≤ supportCap Λ :=
  le_trans (one_le_exp_iff.mpr (by positivity)) (Nat.le_ceil _)

theorem scope_one (H : SimpleGraph I) (part : I → B) (Λ : ℝ) (i : I) :
    Scope H part Λ {i} where
  near := by
    refine ⟨i,fun j hj => ?_⟩
    rw [mem_singleton.mp hj]
    exact reach_self (fun _ => closed_adjacent.mpr (.inl rfl)) _ _
  count b := by
    refine le_trans ?_ (cap_one Λ)
    exact_mod_cast (card_filter_le {i} (fun j => part j = b)).trans (by simp)

def pureDrop (H : SimpleGraph I) (part : I → B) (Λ : ℝ) (ha : 0 ≤ A) (i : I)
    (hi : w i ≤ 1) : Atom H part w A Λ where
  support := {i}
  scope := scope_one H part Λ i
  nonempty := singleton_nonempty _
  weight := by rw [sum_singleton]; exact hi.trans (cap_one Λ)
  mult _ := 1
  off _ _ := rfl
  bounds _ := ⟨zero_le_one,one_le_exp_iff.mpr (mul_nonneg ha (sq_nonneg _))⟩
  rate := 0
  rate_nonneg := le_rfl
  drop j := if i = j then 1 else 0
  drop_nonneg _ := by split <;> norm_num

theorem Valid.drop (valid : Valid H part w A Λ x y) (ha : 0 ≤ A) (i : I)
    (hi : w i ≤ 1) :
    w i * (∑ j ∈ neighbors H i, x j*w j) ≤ x i*w i*(Λ-load (neighbors H) w i) + y i := by
  have d := valid (pureDrop H part Λ ha i hi)
  have e (j : I) : ∑ k ∈ neighbors H j, (if i = k then (1:ℝ) else 0)*w k =
      if H.Adj i j then w i else 0 := by
    rw [SimpleGraph.adj_comm]
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,adjacent]
  have cost :
      (∑ j, x j * (pureDrop H part Λ ha i hi).cost j) =
        x i*w i*(Λ-load (neighbors H) w i) - w i * (∑ j ∈ neighbors H i, x j*w j) := by
    simp only [Atom.cost,pureDrop,zero_mul,zero_add,e,mul_sub,sum_sub_distrib]
    congr 1
    · simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
      ring
    rw [neighbors,sum_filter,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  have price : (∑ j, y j * (pureDrop H part Λ ha i hi).usage j) = y i := by
    simp [Atom.usage,pureDrop]
  rw [cost,price] at d
  linarith

def prices (H : SimpleGraph I) (w x y : I → ℝ) : Sparse.Price I where
  entropy i := x i*w i
  support i := y i
  pair i j := if H.Adj i j then (x i+x j)*w i*w j else 0

private def directed (H : SimpleGraph I) (w x m : I → ℝ) (i j : I) :=
  if H.Adj i j then x i*w i*w j*(m i-1)*(m j-1) else 0

omit [Fintype I] [DecidableEq I] in
private theorem pair_charge (H : SimpleGraph I) (w x y m : I → ℝ) (U : Finset I) :
    (prices H w x y).pairs U U m / 2 =
      ∑ i ∈ U, ∑ j ∈ U, directed H w x m i j := by
  have e (i j : I) : (prices H w x y).pair i j*(m i-1)*(m j-1) =
      directed H w x m i j + directed H w x m j i := by
    simp only [prices,directed]
    rw [SimpleGraph.adj_comm (G:=H) (u:=j) (v:=i)]
    split <;> ring
  simp only [Sparse.Price.pairs,e,sum_add_distrib]
  have h : (∑ i ∈ U, ∑ j ∈ U, directed H w x m j i) =
      ∑ i ∈ U, ∑ j ∈ U, directed H w x m i j := sum_comm
  rw [h]
  ring

def extend (U : Finset I) (m : I → ℝ) (i : I) := if i ∈ U then m i else 1

private theorem in_support (H : SimpleGraph I) (w x m : I → ℝ) {i : I} (hi : i ∈ U) :
    x i*multiplier H w (extend U m) i =
      x i*w i*charge (m i) + ∑ j ∈ U, directed H w x m i j := by
  rw [multiplier,show extend U m i = m i from ite_eq_left hi,mul_add,← mul_assoc]
  congr 1
  rw [neighbors,sum_filter,mul_sum,mul_sum]
  refine Eq.trans (sum_subset (subset_univ U) ?_).symm ?_
  · intro j _ hj
    simp [extend,hj]
  refine sum_congr rfl fun j hj => ?_
  simp only [extend,ite_eq_left hj,directed]
  split <;> ring

theorem price_eq (H : SimpleGraph I) (w x y m : I → ℝ) (U : Finset I) :
    (∑ i, x i*multiplier H w (extend U m) i) + (∑ i ∈ U, y i) =
      (prices H w x y).singles U m + (prices H w x y).pairs U U m/2 := by
  have off (i : I) (_ : i ∈ univ) (hi : i ∉ U) :
      x i*multiplier H w (extend U m) i = 0 := by
    simp [multiplier,extend,hi,charge]
  rw [pair_charge,← sum_subset (subset_univ U) off,
    sum_congr rfl (fun i hi => in_support H w x m hi)]
  simp only [Sparse.Price.singles,prices,sum_add_distrib]
  ring

theorem Valid.tested (valid : Valid H part w A Λ x y) (ha : 0 ≤ A)
    (hw : ∀ i, 0 ≤ w i) (scope : Scope H part Λ U)
    (small : (∑ i ∈ U, w i) ≤ supportCap Λ) :
    (prices H w x y).tested U (upper A Λ) := by
  intro J sub m hm
  by_cases ne : J.Nonempty
  · let a : Atom H part w A Λ :=
      { support := J
        scope := scope.subset sub
        nonempty := ne
        weight := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)).trans small
        mult := extend J m
        off := fun _ hi => ite_eq_right hi
        bounds := by
          intro i
          unfold extend
          split
          next hi => exact hm i hi
          exact ⟨zero_le_one,one_le_exp_iff.mpr (mul_nonneg ha (sq_nonneg _))⟩
        rate := 1
        rate_nonneg := zero_le_one
        drop := fun _ => 0
        drop_nonneg := fun _ => le_rfl }
    rw [← price_eq]
    have h := valid a
    have e : (∑ i, y i*a.usage i) = ∑ i ∈ J, y i := by
      simp only [a,Atom.usage,zero_add,mul_ite,mul_one,mul_zero]
      rw [← sum_filter]
      simp
    rw [e] at h
    simpa only [Atom.cost,a,zero_mul,one_mul,add_zero,sum_const_zero,mul_zero,sub_zero] using h
  rw [not_nonempty_iff_eq_empty.mp ne]
  simp [Sparse.Price.singles,Sparse.Price.pairs]

end Dual

end
end CliqueFreePacking.Drift
