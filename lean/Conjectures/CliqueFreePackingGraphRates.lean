import Conjectures.CliqueFreePackingColumns

/-!
# Recovering the adjustment rates

Assemble the finite combination, leaving multipliers neutral and
drop rates zero at isolated vertices. The budgets there hold
exactly. At every other vertex the strict slack in the target
adds one to the coefficient of the incident edge mass.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {I B J : Type} [Fintype I] [DecidableEq I] [Fintype J] {H : SimpleGraph I}
    {w : I → ℝ} {part : I → B} {A g Λ : ℝ}

variable (op : J → Atom H part w A Λ) (t : J → ℝ) (ht : ∀ j, 0 ≤ t j)

def combine : Adjustment I J where
  mult j i := if live H i then (op j).mult i else 1
  rate j := t j * (op j).rate
  drop i := if live H i then ∑ j, t j * (op j).drop i else 0
  mult_nonneg j i := by split; exact ((op j).bounds i).1; exact zero_le_one
  rate_nonneg j := mul_nonneg (ht j) (op j).rate_nonneg
  drop_nonneg i := by
    split
    · exact sum_nonneg fun j _ => mul_nonneg (ht j) ((op j).drop_nonneg i)
    exact le_rfl

def bindings (i : I) := univ.filter fun j => i ∈ (op j).support

theorem bound_iff {i : I} {j : J} : j ∈ bindings op i ↔ i ∈ (op j).support :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem combined_count (b : B) (j : J) :
    readsCount (group part b) (bindings op) j ≤ supportCap Λ := by
  have e : (group part b).filter (fun i => j ∈ bindings op i) =
      (op j).support.filter (fun i => part i = b) := by
    ext i
    simp only [mem_filter,group_mem,bound_iff,and_comm]
  rw [readsCount,e]
  exact (op j).scope.count b

theorem combined_weight (j : J) :
    ∑ i, w i * incident (bindings op i) j ≤ supportCap Λ := by
  refine le_trans (le_of_eq ?_) (op j).weight
  simp only [incident,bound_iff,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  simp

theorem combined_usage (i : I) :
    (combine op t ht).drop i + ∑ j ∈ bindings op i, (combine op t ht).rate j ≤
      ∑ j, t j * (op j).usage i := by
  simp only [combine,bindings,Atom.usage,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_filter]
  refine add_le_add_left ?_ _
  split
  · exact le_rfl
  exact sum_nonneg fun j _ => mul_nonneg (ht j) ((op j).drop_nonneg i)

omit [DecidableEq I] in
private theorem neighbor_live {i k : I} (hk : k ∈ neighbors H i) : live H k :=
  ⟨i,adjacent.mpr (adjacent.mp hk).symm⟩

theorem combined_cost (i : I) (hi : live H i) :
    (∑ j, (combine op t ht).rate j *
      (combine op t ht).multiplierCost (neighbors H) w j i) +
      (combine op t ht).drop i * w i * (Λ - load (neighbors H) w i) -
      w i * (∑ k ∈ neighbors H i, (combine op t ht).drop k * w k) =
    ∑ j, t j * (op j).cost i := by
  have mult (j : J) : (combine op t ht).multiplierCost (neighbors H) w j i =
      multiplier H w (op j).mult i := by
    simp only [Adjustment.multiplierCost,combine,ite_eq_left hi,multiplier]
    exact congrArg (fun x => w i*charge ((op j).mult i) + w i*x)
      (sum_congr rfl fun k hk => by rw [ite_eq_left (neighbor_live hk)])
  have drop : (∑ k ∈ neighbors H i, (combine op t ht).drop k * w k) =
      ∑ j, t j * ∑ k ∈ neighbors H i, (op j).drop k * w k := by
    simp only [combine,mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (neighbor_live hk),sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [drop]
  simp only [mult]
  simp only [combine,ite_eq_left hi,Atom.cost,mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib,mul_sum,sum_mul,← mul_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem combined_budget (i : I)
    (pay : ∑ j, t j*column (op j) (.inl i) < target H w g Λ (.inl i)) :
    (combine op t ht).Budget (neighbors H) w Λ (g+1) i := by
  by_cases hi : live H i
  · simp only [target,slack,ite_eq_left hi,column,Sum.elim_inl] at pay
    unfold Adjustment.Budget
    rw [← combined_cost op t ht i hi] at pay
    linarith only [pay]
  have empty := not_nonempty_iff_eq_empty.mp hi
  simp [Adjustment.Budget,Adjustment.multiplierCost,load,triangles,combine,hi,empty,charge]

theorem assemble (ha : 0 ≤ A)
    (pay : ∀ i, ∑ j, t j*column (op j) i < target H w g Λ i) :
    ∃ center : J → I, GraphOperations H part w (combine op t ht) (bindings op) center A (g+1) Λ := by
  have hu : 1 ≤ upper A Λ := one_le_exp_iff.mpr (mul_nonneg ha (sq_nonneg _))
  choose center near using (fun j => (op j).scope.near)
  refine ⟨center,?_,?_,?_,?_,combined_count op,combined_weight op,?_,?_⟩
  · intro i j h
    simp only [combine]
    split
    · exact (op j).off i (fun hi => h ((bound_iff op).mpr hi))
    rfl
  · intro j
    obtain ⟨i,hi⟩ := (op j).nonempty
    exact ⟨i,(bound_iff op).mpr hi⟩
  · intro i
    exact (combined_usage op t ht i).trans (pay (.inr i)).le
  · intro j i
    simp only [combine]
    split
    · exact ((op j).bounds i).2
    exact hu
  · exact fun i => combined_budget op t ht i (pay (.inl i))
  exact fun i j hj => near j i ((bound_iff op).mp hj)

variable {r : ℕ}

def GraphBound (r : ℕ) (A g Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w : I → ℝ),
    NoClique H r → PartMatching H part →
    (∀ i, 0 < w i ∧ w i ≤ 1) → (∀ i, load (neighbors H) w i ≤ Λ) →
    Bound H part w A g Λ

theorem GraphBound.adjustments (bound : GraphBound r A g Λ) (ha : 0 ≤ A) (hl : 0 < Λ) :
    GraphAdjustments r A (g+1) Λ := by
  intro I B _ _ _ _ H part w free mat hw load
  obtain ⟨J,fj,op,t,ht,pay⟩ := (bound H part w free mat hw load).realize (fun i => (hw i).1) hl
  obtain ⟨center,h⟩ := assemble op t ht ha pay
  exact ⟨J,fj,combine op t ht,bindings op,center,h⟩

theorem packing_of_graph_bound (ha : 0 ≤ A) (hg : 0 ≤ g)
    (bound : ∀ᶠ Λ : ℝ in atTop, GraphBound r A g Λ) :
    ∀ᶠ d : ℝ in atTop, Packing r (1000*exp (2*(g+2))) d := by
  rw [show g+2 = g+1+1 by ring]
  refine packing_of_graph_adjustments ha (by linarith) ?_
  filter_upwards [bound,eventually_gt_atTop 0] with Λ b h
  exact b.adjustments ha h

end Dual

end
end CliqueFreePacking.Drift
