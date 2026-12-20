import Conjectures.CliqueFreePackingKernelStep

/-!
# Walks in a weighted neighborhood

Start with the other vertex of an ordered triangle, conditioned
on the first two. Outside the neighborhood use the identity
transition. This keeps every row stochastic, even at an isolated
vertex, without adding mass to the triangle law.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ} {l : ℝ} {i j k : V}
    {K : V → V → V → ℝ}

structure Regular (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) : Prop where
  weight : ∀ i, 0 < q i
  positive : 0 < l
  thick : Thick G q (1/l)

def transition (G : SimpleGraph V) (q : V → ℝ) (i j k : V) :=
  if G.Adj i j then term G q i j k / arcMass G q i j else if j = k then 1 else 0

def hold (K : V → V → V → ℝ) (i j k : V) :=
  ((if j = k then 1 else 0) + K i j k)/2

def lazyStep (G : SimpleGraph V) (q : V → ℝ) := hold (transition G q)

theorem Stochastic.hold (rows : Stochastic K) : Stochastic (Dual.hold K) where
  nonneg i j k := by
    have := rows.nonneg i j k
    unfold Dual.hold
    split <;> positivity
  unit i j := by
    simp only [Dual.hold,← sum_div,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,rows.unit]
    norm_num

theorem Reversible.hold (rev : Reversible G q K) : Reversible G q (Dual.hold K) := by
  intro i j k
  by_cases h : j = k
  · subst k; rfl
  simp only [Dual.hold,ite_eq_right h,ite_eq_right (Ne.symm h),zero_add,← mul_div_assoc,rev i j k]

theorem arcMass_swap (G : SimpleGraph V) (q : V → ℝ) (i j : V) :
    arcMass G q i j = arcMass G q j i :=
  sum_congr rfl (fun _ _ => term_swap _ _ _ _ _)

theorem no_step (bad : ¬G.Adj i k) (q : V → ℝ) (e : G.Adj i j) :
    transition G q i j k = 0 := by
  simp [transition,e,term,Tri,bad]

namespace Regular

variable (r : Regular G q l)

include r

theorem mass_pos (e : G.Adj i j) : 0 < arcMass G q i j := by
  rw [arcMass,term_sum,ite_eq_left e]
  exact mul_pos (mul_pos (r.weight i) (r.weight j))
    ((one_div_pos.mpr r.positive).trans_le (r.thick i j e))

theorem flow (i j k : V) :
    arcMass G q i j*transition G q i j k = term G q i j k := by
  by_cases e : G.Adj i j
  · rw [transition,ite_eq_left e,mul_div_cancel₀ _ (r.mass_pos e).ne']
  simp [arcMass_zero e,term,Tri,e]

theorem reversible : Reversible G q (transition G q) := by
  intro i j k
  rw [r.flow,r.flow,term_flip]

theorem rows : Stochastic (transition G q) where
  nonneg i j k := by
    rw [transition]
    split
    · exact div_nonneg (term_nonneg r.weight _ _ _ _) (arcMass_nonneg r.weight _ _ _)
    split <;> norm_num
  unit i j := by
    by_cases e : G.Adj i j
    · simp only [transition,ite_eq_left e,← sum_div]
      exact div_self (r.mass_pos e).ne'
    simp [transition,e]

theorem density : BoundedDensity G q (transition G q) l := by
  intro i j e k
  rw [transition,ite_eq_left e,div_le_iff₀ (r.mass_pos e),arcMass,term_sum,ite_eq_left e]
  have hi := r.weight i
  have hj := r.weight j
  have hk := r.weight k
  have hl := r.positive
  have h := (div_le_iff₀ hl).mp (r.thick i j e)
  unfold term
  split
  · linarith only [mul_le_mul_of_nonneg_left h (mul_pos (mul_pos hi hj) hk).le]
  have := (one_div_pos.mpr hl).trans_le (r.thick i j e)
  positivity

end Regular

end Dual

end
end CliqueFreePacking.Drift
