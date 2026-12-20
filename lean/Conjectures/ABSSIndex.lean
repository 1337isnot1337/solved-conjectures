import Conjectures.ABSSConcentrate

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

def tally (b : Bool) (U : Finset V) (u : ℝ) : Trial V V where
  T := U
  c _ := 1
  E := atIndex b
  scale := u

namespace Round
variable {S : State G} (A : Round S) {b : Bool} {U : Finset V} {u τ : ℝ}

theorem ksq : 1 ≤ A.K^2 := one_le_pow₀ A.k1.le

theorem tally_sparse (sub : U ⊆ S.live b) (sz : (U.card:ℝ) ≤ u) (pu : 0 < u)
    (hi : 1 ≤ τ*u) : (tally b U u).Sparse A τ := by
  refine ⟨pu,by change (U.card:ℝ) ≤ 2*u; linarith,fun _ _ => ⟨zero_le_one,A.ksq⟩,?_,?_⟩
  · intro x h
    exact (A.M.risk_index (b:=b) (sub h)).le.trans (by linarith [A.h1])
  · intro a _
    apply le_trans _ hi
    rw [Nat.cast_le_one]
    refine card_le_one.mpr fun x hx y hy => ?_
    have ex : side b a = x := (mem_filter.mp hx).2
    have ey : side b a = y := (mem_filter.mp hy).2
    exact ex.symm.trans ey

theorem tally_expected (sub : U ⊆ S.live b) (u : ℝ) :
    (1-A.θ)*(U.card:ℝ) ≤ (tally b U u).expected A ∧
    (tally b U u).expected A ≤ (1-A.θ+A.θ^2)*(U.card:ℝ) := by
  have h (x : V) := clear_bounds A.prop_pos (atIndex b x)
  have e (x : V) (hx : x ∈ U) : 1-A.θ ≤ clear A.P A.θ (atIndex b x) ∧
      clear A.P A.θ (atIndex b x) ≤ 1-A.θ+A.θ^2 := by
    simpa only [A.M.risk_index (b:=b) (sub hx),mul_one] using h x
  simp only [Trial.expected,tally,one_mul]
  constructor
  · apply le_trans _ (sum_le_sum (s:=U) fun x hx => (e x hx).1)
    rw [sum_const,nsmul_eq_mul,mul_comm]
  · apply (sum_le_sum fun x hx => (e x hx).2).trans
    rw [sum_const,nsmul_eq_mul,mul_comm]

end Round

end
end ABSS
