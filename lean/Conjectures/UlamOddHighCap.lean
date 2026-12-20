import Conjectures.UlamOddHighDegrees

/-! Each source edge contains a d-set extended by a point from its link cover. Pair those extensions with a target (d+1)-set in the permutation average. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem target_cost (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (no : ¬ Hit A B h) (loss : d ∉ sizes A (arity d) h) (tu : T.card = d+1) :
    codegree B T * A.card ≤
      (Fintype.card V)^d * (arity d * h) * (h*(Fintype.card V)^d) := by
  let P := powersetCard d (univ : Finset V)
  have lo : d < arity d := by unfold arity; omega
  have cover (e) (he : e ∈ A) : ∃ s ∈ P, s ⊆ e := by
    obtain ⟨s,l,size⟩ := exists_subset_card_eq (lo.le.trans_eq (a _ he).symm)
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,size⟩,l⟩
  have each (s : Finset V) (hs : s ∈ P) :
      codegree B T * codegree A s ≤ (arity d*h)*(h*(Fintype.card V)^d) := by
    have eq := (mem_powersetCard.mp hs).2
    obtain ⟨C,cap,sep,get⟩ := missing (T:=s) (h:=h) a (eq.trans_lt lo)
      (fun t => loss (mem_sizes.mpr ⟨lo,s,eq,t⟩))
    refine (Nat.mul_le_mul_left _ (charge A s C get)).trans ?_
    rw [mul_sum]
    have cost (x : V) (hx : x ∈ C) : codegree B T * codegree A (insert x s) ≤ h*(Fintype.card V)^d := by
      have len : (insert x s).card = d+1 := by
        rw [card_insert_of_notMem (disjoint_left.mp sep hx),eq]
      have c := product a b (len.trans tu.symm) no
      rw [len,show arity d-(d+1) = d by unfold arity; omega,mul_comm (codegree A _)] at c
      exact c
    refine (sum_le_sum cost).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ cap
  refine (Nat.mul_le_mul_left _ (covered_sum _ P cover)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum each).trans ?_
  rw [sum_const,smul_eq_mul,show P = powersetCard d univ from rfl,
    card_powersetCard,card_univ,mul_assoc ((Fintype.card V)^d)]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

theorem dense_sizes (b : Uniform (arity d) B) (x : V) (h : ℕ) (small : arity d*h ≤ Fintype.card V)
    (big : (Fintype.card V)^d * (arity d*h)^d < degree B x) :
    d < (sizes B (arity d) h).card := by
  by_contra! low
  have a := branches b {x} (by simp [arity]) h
  rw [single,card_singleton,budget,Nat.card_Ico] at a
  apply big.not_ge
  refine a.trans (budget_mono small ?_ ?_)
  · exact (card_le_card (show (Ico 1 (arity d)).filter (· ∈ sizes B (arity d) h) ⊆
      sizes B (arity d) h from fun _ hi => (mem_filter.mp hi).2)).trans low
  have lim := card_filter_le (Ico 1 (arity d)) (· ∈ sizes B (arity d) h)
  rw [Nat.card_Ico] at lim
  rw [Nat.add_sub_of_le lim]
  unfold arity
  omega

end
end Ulam.Odd.High
