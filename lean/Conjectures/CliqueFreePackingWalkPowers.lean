import Conjectures.CliqueFreePackingWalk

/-!
# Reversible iterates of the neighborhood walk

The initial transition commutes with its lazy version. We can
apply the lazy step to either end of the walk. This gives both
the density estimate and the forward recursion for leakage.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ} {l : ℝ}
    {P Q : V → V → V → ℝ}

def chain (P Q : V → V → V → ℝ) (i j k : V) := ∑ u, P i j u * Q i u k

def Trapped (G : SimpleGraph V) (P : V → V → V → ℝ) :=
  ∀ i j k, G.Adj i j → ¬G.Adj i k → P i j k = 0

theorem chain_assoc (P Q R : V → V → V → ℝ) :
    chain (chain P Q) R = chain P (chain Q R) := by
  funext i j k
  simp only [chain,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem hold_left (P Q : V → V → V → ℝ) (i j k : V) :
    chain (hold P) Q i j k = (Q i j k + chain P Q i j k)/2 := by
  simp only [chain,hold,div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,← sum_div,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem hold_right (P Q : V → V → V → ℝ) (i j k : V) :
    chain P (hold Q) i j k = (P i j k + chain P Q i j k)/2 := by
  simp only [chain,hold,← mul_div_assoc,mul_add,mul_ite,mul_one,mul_zero,← sum_div,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem Stochastic.chain (a : Stochastic P) (b : Stochastic Q) : Stochastic (Dual.chain P Q) where
  nonneg i j k := sum_nonneg fun u _ => mul_nonneg (a.nonneg i j u) (b.nonneg i u k)
  unit i j := by
    unfold Dual.chain
    rw [sum_comm]
    simp only [← mul_sum,b.unit,mul_one,a.unit]

theorem Reversible.chain (a : Reversible G q P) (b : Reversible G q Q)
    (comm : Dual.chain P Q = Dual.chain Q P) : Reversible G q (Dual.chain P Q) := by
  intro i j k
  conv_rhs => rw [comm]
  rw [Dual.chain,Dual.chain,mul_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_assoc,a i j u,← mul_assoc,b i k u]
  ring

omit [Fintype V] in
theorem Trapped.hold (a : Trapped G P) : Trapped G (Dual.hold P) := by
  intro i j k e no
  have ne : j ≠ k := fun h => no (h ▸ e)
  simp [Dual.hold,a i j k e no,ne]

theorem Trapped.chain (a : Trapped G P) (b : Trapped G Q) : Trapped G (Dual.chain P Q) := by
  intro i j k e no
  refine sum_eq_zero fun u _ => ?_
  by_cases h : G.Adj i u
  · rw [b i u k h no,mul_zero]
  rw [a i j u e h,zero_mul]

theorem BoundedDensity.chain (b : BoundedDensity G q Q l) (a : Stochastic P)
    (h : Trapped G P) : BoundedDensity G q (Dual.chain P Q) l := by
  intro i j e k
  calc
    _ ≤ ∑ u, P i j u*(l*q k) := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : G.Adj i u
      · exact mul_le_mul_of_nonneg_left (b i u hu k) (a.nonneg i j u)
      rw [h i j u e hu,zero_mul,zero_mul]
    _ = _ := by rw [← sum_mul,a.unit,one_mul]

def walk (G : SimpleGraph V) (q : V → ℝ) : ℕ → V → V → V → ℝ
  | 0 => transition G q
  | n+1 => chain (lazyStep G q) (walk G q n)

theorem walk_succ (G : SimpleGraph V) (q : V → ℝ) (n : ℕ) :
    walk G q (n+1) = chain (walk G q n) (lazyStep G q) := by
  induction n with
  | zero =>
    funext i j k
    rw [walk,walk,lazyStep,hold_left,hold_right]
    rfl
  | succ n ih =>
    rw [walk,ih,← chain_assoc,← walk,ih]

theorem step_trapped (G : SimpleGraph V) (q : V → ℝ) : Trapped G (transition G q) :=
  fun _ _ _ e no => no_step no q e

theorem walk_trapped (G : SimpleGraph V) (q : V → ℝ) (n : ℕ) : Trapped G (walk G q n) := by
  induction n with
  | zero => exact step_trapped G q
  | succ n ih => exact Trapped.chain (Trapped.hold (step_trapped G q)) ih

namespace Regular
variable (r : Regular G q l)
include r

theorem walk_rows (n : ℕ) : Stochastic (walk G q n) := by
  induction n with
  | zero => exact r.rows
  | succ n ih => exact r.rows.hold.chain ih

theorem walk_rev (n : ℕ) : Reversible G q (walk G q n) := by
  induction n with
  | zero => exact r.reversible
  | succ n ih =>
    exact Reversible.chain (Reversible.hold r.reversible) ih (walk_succ G q n)

theorem walk_density (n : ℕ) : BoundedDensity G q (walk G q n) l := by
  induction n with
  | zero => exact r.density
  | succ n ih =>
    exact BoundedDensity.chain ih r.rows.hold (Trapped.hold (step_trapped G q))

end Regular
end Dual

end
end CliqueFreePacking.Drift
