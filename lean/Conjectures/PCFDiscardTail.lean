import Conjectures.PCFDiscardUnion

/-! Discarded and late proposals in a test or a block. The bound
is uniform over prefixes and conditional on the stated schedule
and available-list guarantees for all histories. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}
variable {N : V → Finset V} {f g : V → Option C} {σ : V → Fin R}
  {U : Finset V} {i r : ℕ}

theorem discard_tail (rates : Discard.Rates ε Q R J) (sn : Simple N)
    (lists : ∀ x, (A x).card = Q) (hr : r ≤ R) (hn : n ≤ Q)
    (size : ∀ i < r, ((slot f σ i S).card:ℝ) ≤ 3*n/R)
    (outside : ∀ i < r, ∀ x ∈ S, ((slot f σ i (N x)).card:ℝ) ≤ 2*Q/R)
    (spares : ∀ i < r, ∀ x ∈ S, ∀ ω, ε/2*Q ≤ ((spare N A (stage N A f σ ω i) x).card:ℝ)) :
    prob (fun ω => ∃ i ≤ r, ε*n <
      ((trouble A J ω (stage N A f σ ω i) (past f σ i S)).card:ℝ)) ≤
        (R:ℝ)*exp (-((ε/(100*R))^2/16)*n) := by
  let fail (j : ℕ) (ω : Tape V C) := ε*n/R <
    ((trouble A J ω (stage N A f σ ω (j+1)) (slot f σ j S)).card:ℝ)
  have union := prob_exists (range r) fail
  refine le_trans (prob_mono ?_) (union.trans ?_)
  · rintro ω ⟨i,hi,bad⟩
    by_contra good
    apply not_le.mpr bad
    exact Discard.total rates hr
      (fun j hj => le_of_not_gt fun hit => good ⟨j,mem_range.mpr hj,hit⟩) hi
  have each (j : ℕ) (hj : j ∈ range r) :
      prob (fail j) ≤ exp (-((ε/(100*R))^2/16)*n) :=
    Discard.round_tail sn rates lists hn (size j (mem_range.mp hj))
      (outside j (mem_range.mp hj)) (spares j (mem_range.mp hj))
  apply (sum_le_sum each).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (exp_pos _).le

end
end PCF
