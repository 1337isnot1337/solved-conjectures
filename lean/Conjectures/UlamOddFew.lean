import Conjectures.UlamOddTall

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {A B : System (Fin n)} {T : Finset (Fin n)}

theorem middle (b : Uniform (arity d) B) (T : Finset (Fin n)) {z : ℝ} (hz : 0 ≤ z) :
    ((B.filter fun e => (e ∩ T).card = d+1).card:ℝ) ≤
      (cores B T d z).card*(n:ℝ)^d + (T.card:ℝ)^(d+1)*z := by
  let D := powersetCard (d+1) T
  let Q := cores B T d z
  have cap (U) (hU : U ∈ D) : ((outside B T U).card:ℝ) ≤
      (if U ∈ Q then (n:ℝ)^d else 0) + z := by
    split
    · have v := (out_uniform b T U).capacity
      rw [Fintype.card_fin,(mem_powersetCard.mp hU).2,
        show arity d-(d+1) = d by unfold arity; omega] at v
      exact le_add_of_le_of_nonneg (by exact_mod_cast v) hz
    next miss =>
      rw [zero_add]
      exact le_of_not_gt fun h => miss (mem_filter.mpr ⟨hU,h.le⟩)
  have s : D.filter (· ∈ Q) = Q := by
    exact filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
  have est := sum_le_sum cap
  rw [sum_add_distrib,← sum_filter,s,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at est
  apply (Nat.cast_le.mpr (layer B T d) : (_:ℝ) ≤ _).trans
  rw [Nat.cast_sum]
  apply est.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast power_bound T (d+1)) hz) _

theorem mass (b : Uniform (arity d) B) (stop : Stop (arity d) p A B T)
    (av : Available A d p) {z : ℝ} (hz : 0 ≤ z) :
    (B.card:ℝ) ≤
      rules (arity d) * (((d:ℝ)+1) * ((n:ℝ)^d * ((arity d:ℝ)*p * ((T.card:ℝ)+(arity d:ℝ)*p)^d))) +
      ((cores B T d z).card*(n:ℝ)^d + (T.card:ℝ)^(d+1)*z) +
      (T.card:ℝ)^(d+2)*(n:ℝ)^(d-1) := by
  have sub : B ⊆ (B.filter fun e => (e ∩ T).card ≤ d) ∪
      (B.filter fun e => (e ∩ T).card = d+1) ∪ (B.filter fun e => d+1 < (e ∩ T).card) := by
    intro e he
    simp only [mem_union,mem_filter,he,true_and]
    omega
  have raw := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  apply (Nat.cast_le.mpr raw : (_:ℝ) ≤ _).trans
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (by exact_mod_cast rare b stop av) (middle b T hz))
    (by exact_mod_cast tall b T)

end Low

end
end Ulam.Odd
