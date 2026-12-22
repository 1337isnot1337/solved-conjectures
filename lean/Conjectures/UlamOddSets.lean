import Conjectures.UlamOddDefs

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

/-! For the balanced sunflower argument we need the intersection lemma of
Frankl and Katona (Bradač, Bucić and Sudakov, Proposition 6,
https://arxiv.org/pdf/2110.11319v2#page=4). Charge each row uniformly to
its members. The induction bounds the total charge at each column by one. -/

namespace Incidence
variable {X Y : Type} {I : Finset X} {S : Finset Y} {R : X → Y → Prop}

def row (S : Finset Y) (R : X → Y → Prop) (i : X) := S.filter (R i)

def col (I : Finset X) (R : X → Y → Prop) (y : Y) := I.filter (fun i => R i y)

def common (S : Finset Y) (R : X → Y → Prop) (J : Finset X) :=
  S.filter fun y => ∀ i ∈ J, R i y

theorem weigh (pos : ∀ i ∈ I, (row S R i).Nonempty)
    (localBound : ∀ i ∈ I, ∀ y ∈ S, R i y → (col I R y).card ≤ (row S R i).card) :
    I.card ≤ S.card := by
  let w (i : X) : ℝ := ((row S R i).card:ℝ)⁻¹
  have unit (i) (hi : i ∈ I) : ∑ y ∈ S, (if R i y then w i else 0) = 1 := by
    have p := card_pos.mpr (pos i hi)
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (show ((row S R i).card:ℝ) ≠ 0 by positivity)
  have bound (y) (hy : y ∈ S) : ∑ i ∈ I, (if R i y then w i else 0) ≤ 1 := by
    rw [← sum_filter]
    change ∑ i ∈ col I R y, w i ≤ 1
    rcases (col I R y).eq_empty_or_nonempty with e|ne
    · simp [e]
    have p := card_pos.mpr ne
    calc
      _ ≤ ∑ _ ∈ col I R y, ((col I R y).card:ℝ)⁻¹ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨u,v⟩ := mem_filter.mp hi
        unfold w
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast localBound i u y hy v)
      _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have total : (I.card:ℝ) ≤ (S.card:ℝ) := by
    calc
      _ = ∑ _ ∈ I, (1:ℝ) := by simp
      _ = ∑ i ∈ I, ∑ y ∈ S, (if R i y then w i else 0) :=
        sum_congr rfl fun i hi => (unit i hi).symm
      _ ≤ _ := by rw [sum_comm]; simpa using sum_le_sum bound
  exact_mod_cast total

end Incidence

end
end Ulam.Odd
