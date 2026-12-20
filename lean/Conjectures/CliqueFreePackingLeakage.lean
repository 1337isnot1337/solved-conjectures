import Conjectures.CliqueFreePackingExpansionCaps

/-!
# Leakage from an expanded neighborhood

A walk starting in the old set can reach a vertex outside
the enlarged set only by an off-diagonal step. Both the old
row and that step have bounded density. The remaining mass
is covered by the preceding leakage estimate.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ} {l : ℝ}
    {i j u z : V} {n : ℕ}

namespace Regular
variable (reg : Regular G q l)

include reg

theorem step_off (e : G.Adj i u) (ne : u ≠ z) : lazyStep G q i u z ≤ l*q z := by
  rw [lazyStep,hold,ite_eq_right ne,zero_add]
  exact (half_le_self (reg.rows.nonneg i u z)).trans (reg.density i u e z)

private theorem inside_atom (e : G.Adj i j) (hu : u ∈ expand G q l j n)
    (hz : z ∉ expand G q l j (n+1)) :
    walk G q n i j u * lazyStep G q i u z ≤
      if G.Adj z u then l^2*q z*q u else 0 := by
  have ne : u ≠ z := by
    rintro rfl
    exact hz (mem_union_left _ hu)
  have hp := reg.positive
  have hq := reg.weight u
  have zero : 0 ≤ if G.Adj z u then l^2*q z*q u else 0 := by
    have := reg.weight z
    split <;> positivity
  by_cases adj : G.Adj i u
  · by_cases pair : G.Adj z u
    · rw [ite_eq_left pair]
      refine (mul_le_mul (reg.walk_density n i j e u) (reg.step_off adj ne)
        (reg.rows.hold.nonneg i u z) (by positivity)).trans (le_of_eq ?_)
      ring
    have a : transition G q i u z = 0 := by
      simp [transition,adj,term,Tri,show ¬G.Adj u z from fun h => pair h.symm]
    rw [lazyStep,hold,ite_eq_right ne,a,zero_add,zero_div,mul_zero]
    exact zero
  rw [walk_trapped G q n i j u e adj,zero_mul]
  exact zero

theorem inside_estimate (e : G.Adj i j) (hz : z ∉ expand G q l j (n+1)) :
    (∑ u ∈ expand G q l j n, walk G q n i j u * lazyStep G q i u z) ≤
      if G.Adj i z then l^2*q z*threshold l else 0 := by
  by_cases a : G.Adj i z
  · rw [ite_eq_left a]
    have sm : intoSet G q (expand G q l j n) z ≤ threshold l :=
      le_of_not_ge (fun h => hz (mem_union_right _ (front_mem.mpr h)))
    refine le_trans (sum_le_sum fun _ hu => reg.inside_atom e hu hz) ?_
    rw [← sum_filter,← mul_sum]
    exact mul_le_mul_of_nonneg_left sm (mul_nonneg (sq_nonneg _) (reg.weight z).le)
  rw [ite_eq_right a]
  refine le_of_eq (sum_eq_zero fun u _ => ?_)
  by_cases b : G.Adj i u
  · rw [show lazyStep G q i u z = 0 from Trapped.hold (step_trapped G q) i u z b a,mul_zero]
  rw [walk_trapped G q n i j u e b,zero_mul]

theorem inside_total (e : G.Adj i j) (cap : load (neighbors G) q i ≤ exp l) (n : ℕ) :
    (∑ z ∈ (expand G q l j (n+1))ᶜ, ∑ u ∈ expand G q l j n,
      walk G q n i j u*lazyStep G q i u z) ≤ 1/l^4 := by
  refine le_trans (sum_le_sum fun _ hz => reg.inside_estimate e (mem_compl.mp hz)) ?_
  have nn (z : V) : 0 ≤ if G.Adj i z then l^2*q z*threshold l else 0 := by
    have := reg.weight z
    have := threshold_pos reg.positive
    split <;> positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun z _ _ => nn z)) ?_
  rw [← sum_filter,← sum_mul,← mul_sum]
  have hl := reg.positive
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (sq_nonneg l))
    (threshold_pos hl).le).trans (le_of_eq ?_)
  unfold threshold
  field_simp

theorem leakage (e : G.Adj i j) (cap : load (neighbors G) q i ≤ exp l) (n : ℕ) :
    (∑ z ∈ (expand G q l j n)ᶜ, walk G q n i j z) ≤ n*(1/l^4) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,walk]
    refine le_of_eq (sum_eq_zero fun z hz => ?_)
    have no : ¬G.Adj j z := fun h => (mem_compl.mp hz) (adjacent.mpr h)
    simp [transition,e,term,Tri,no]
  | succ n ih =>
    let S := expand G q l j n
    let D := expand G q l j (n+1)
    have eq (z : V) : walk G q (n+1) i j z =
        (∑ u ∈ S, walk G q n i j u * lazyStep G q i u z) +
          ∑ u ∈ Sᶜ, walk G q n i j u * lazyStep G q i u z := by
      rw [walk_succ,chain,sum_add_sum_compl]
    have outside : (∑ z ∈ Dᶜ, ∑ u ∈ Sᶜ, walk G q n i j u * lazyStep G q i u z) ≤
        ∑ u ∈ Sᶜ, walk G q n i j u := by
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      rw [← mul_sum]
      refine mul_le_of_le_one_right ((reg.walk_rows n).nonneg i j u) ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun z _ _ => reg.rows.hold.nonneg i u z)).trans_eq (reg.rows.hold.unit i u)
    rw [sum_congr rfl (fun z _ => eq z),sum_add_distrib,Nat.cast_succ,add_mul,one_mul,add_comm _ (1/l^4)]
    exact add_le_add (reg.inside_total e cap n) (outside.trans ih)

end Regular
end Dual

end
end CliqueFreePacking.Drift
