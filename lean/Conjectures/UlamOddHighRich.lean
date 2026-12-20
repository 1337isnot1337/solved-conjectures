import Conjectures.UlamOddHighGood
import Conjectures.UlamOddHighDegrees
import Conjectures.UlamOddAlignDegree

/-! The link found by capped row weight supplies all three source estimates, including full coverage by each projection. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Ulam.Odd.Align

def rowPrice (d : ℕ) : ℝ := 4*((rules (arity d):ℝ)+1)

theorem source (a : Uniform (arity d) A) (eq : sizes A (arity d) h = range d)
    (sub : B ⊆ A) (len : S.card = d) (ht : h ≤ height n t)
    (top : (arity d:ℝ)^(d+1) ≤ C) (cost : rowPrice d*((d:ℝ)+1) ≤ C) (pt : 0 < t)
    (rows : ∃ P : Finset (Fin n), P.card ≤ arity d*h ∧ t^(d+1) ≤ rowPrice d * weight (around B S) P d t) :
    Source d C t (around B S) := by
  have rp : 0 < rowPrice d := by unfold rowPrice; positivity
  have pc : rowPrice d ≤ C := (le_mul_of_one_le_right rp.le (by simp)).trans cost
  have pos := rp.trans_le pc
  have ar : 1 ≤ (arity d:ℝ) := by unfold arity; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have exp {i} (small : i ≤ d+1) :
      (((arity d*h)^i:ℕ):ℝ) ≤ C * (height n t:ℝ)^i := by
    rw [Nat.cast_pow,Nat.cast_mul,mul_pow]
    exact mul_le_mul ((pow_le_pow_right₀ ar small).trans top)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) i) (by positivity) pos.le
  obtain ⟨P,cap,weight_bound⟩ := rows
  have mass : Uniform (d+1) (around B S) := by
    have u : Uniform (arity d) B := fun e he => a e (sub he)
    have m := u.around S
    rwa [len,show arity d-d=d+1 by unfold arity; omega] at m
  refine ⟨mass,?_,?_,?_⟩
  · intro D _ high
    by_cases sep : Disjoint S D
    · rw [← around_card,around_union sep,around_card]
      have size := card_union_of_disjoint sep.symm
      rw [len] at size
      have left := source_large a eq (show d ≤ (D ∪ S).card by omega)
        (by unfold arity; omega)
      rw [size,show arity d-(D.card+d) = d+1-D.card by unfold arity; omega] at left
      exact ((Nat.cast_le (α:=ℝ)).mpr ((codegree_mono sub _).trans left)).trans
        (exp (Nat.sub_le _ _))
    have empty : around (around B S) D = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e m => ?_
      exact sep (disjoint_union_left.mp (mem_around.mp (mem_around.mp m).2).1).2.symm
    rw [← around_card,empty,card_empty,Nat.cast_zero]
    positivity
  · intro j _ small
    obtain ⟨L,u,c,f⟩ := projection (S:=S) (j:=j) (h:=h) a (by unfold arity; omega) (by
      intro i lo _
      rw [eq]
      exact fun m => (mem_range.mp m).not_ge (by omega))
    refine ⟨L,u,((Nat.cast_le (α:=ℝ)).mpr c).trans (exp (by omega)),?_⟩
    have all (e) (m : e ∈ around B S) : ∃ v ∈ L, v ⊆ e :=
      f e (mem_around.mpr ⟨(mem_around.mp m).1,sub (mem_around.mp m).2⟩)
    rw [filter_true_of_mem all]
    have lim : weight (around B S) P d t ≤ ((d:ℝ)+1)*(around B S).card := by
      rw [← degree_sum mass]
      refine (sum_le_sum (fun y _ => min_le_left (degree (around B S) y:ℝ) (t^d))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    exact weight_bound.trans ((mul_le_mul_of_nonneg_left lim rp.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cost (by positivity)))
  · have e := exp (show 1 ≤ d+1 by omega)
    rw [pow_one,pow_one] at e
    refine ⟨P,((Nat.cast_le (α:=ℝ)).mpr cap).trans e,weight_bound.trans ?_⟩
    apply mul_le_mul_of_nonneg_right pc
    exact sum_nonneg (fun _ _ => by positivity)

end
end Ulam.Odd.High
