import Conjectures.PCFFlexPair

/-! Count possible single-color witnesses after the outside exposure.
The third condition counts ordered pairs, so we allow two orders per witness. -/

namespace PCF.FirstLaw
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] [Fintype C] {N : V → Finset V}
  {A : V → Finset C} {x : V} {f : V → Option C} {Q : ℕ} {α a : ℝ}

theorem lost_count (ha : 0 ≤ α) (hb : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (hf : Sparse N (N x) f Q α) (hd : a^2*(Q:ℝ)^2/4 ≤ deficit N A x) :
    a^2*(Q:ℝ)^2/8 ≤ ∑ c, ((one (N x) (lost N A (N x) f (A x)) c).card:ℝ) := by
  rw [one_card]
  have hm : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hs
  calc
    _ ≤ deficit N A x - (N x).card * (2*α*Q) := by
      linarith only [hd,mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*α*Q by positivity),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (Q:ℝ)),mul_nonneg ha (sq_nonneg (Q:ℝ))]
    _ = ∑ i ∈ N x, (((A i \ A x).card:ℝ) - 2*α*Q) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      exact sum_le_sum fun i hi => (sub_le_sub_left (hf i hi) _).trans
        (lost_card N A (N x) f (A x) i)

theorem pair_targets (ha : 0 ≤ α) (hb : α ≤ a^2/32) (hs : (N x).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (hf : Sparse N (N x) f Q α)
    (hd : deficit N A x < a^2*(Q:ℝ)^2/4)
    (hg : 2*a^2*(Q:ℝ)^2 ≤ ((gaps N x).card:ℝ)) :
    a^2*(Q:ℝ)^3/2 ≤ ∑ c, ((two (gaps N x) (outside N A (N x) f) c).card:ℝ) := by
  have hQ := Nat.cast_nonneg (α:=ℝ) Q
  linarith only [pair_count ha hs lists hf,mul_le_mul_of_nonneg_right hd.le hQ,
    mul_le_mul_of_nonneg_right hg hQ,
    mul_le_mul_of_nonneg_right hb (pow_nonneg hQ 3),mul_nonneg ha (pow_nonneg hQ 3)]

end
end PCF.FirstLaw
