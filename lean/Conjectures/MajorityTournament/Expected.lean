module

public import Conjectures.MajorityTournament.ExpectedBudget
public import Conjectures.MajorityTournament.Tail

/-!
# An initial coloring of score at most eighteen

The first 84 budgets, the later triples and the single degree-three
discount total at most 18,963,915 millionths. The large-degree estimate
adds less than 1/100. Averaging over cyclic shifts finishes the argument.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge
open Finset Rotation

namespace Expectation

variable {m x : ℕ} {G : ℕ → ℕ → Prop}

/-- Expected contribution of one row under uniform independent shifts. -/
def average (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) : ℚ :=
  ((∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x : ℕ) : ℚ) / 3^m

private theorem row_le_budget (ho : Ordered (3*m) G) (hr : Reduced (range (3*m)) G)
    (hx : x < 3*m) :
    average m G x ≤ ((paid m G x + disc (deg (range (3*m)) G x) : ℕ) : ℚ) / 1000000 +
      (if 186 ≤ deg (range (3*m)) G x then average m G x else 0) := by
  split
  · exact le_add_of_nonneg_left (by positivity)
  next hd =>
    rw [add_zero,average,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (1000000 : ℚ)]
    exact_mod_cast row ho hr hx (by omega)

private theorem sum_scaled {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℚ) :
    (∑ i ∈ s, (f i : ℚ) / d) = ((∑ i ∈ s, f i : ℕ) : ℚ) / d := by
  simp only [div_eq_mul_inv,Nat.cast_sum,sum_mul]

theorem total (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hr : Reduced (range (3*m)) G)
    (head : (∑ x ∈ range 84, earlyCost m G x) ≤ 18044749) :
    (∑ x ∈ range (3*m), average m G x) < 19 := by
  have hp : (∑ x ∈ range (3*m), (paid m G x + disc (deg (range (3*m)) G x))) ≤
      18963915 := by
    rw [sum_add_distrib]
    exact Nat.add_le_add (paid_le ho hm head) (disc_le hr)
  have rows := sum_le_sum (s := range (3*m)) fun x hx =>
    row_le_budget ho hr (mem_range.mp hx)
  rw [sum_add_distrib,sum_scaled] at rows
  refine lt_of_le_of_lt rows ?_
  have hq : ((∑ x ∈ range (3*m), (paid m G x + disc (deg (range (3*m)) G x)) : ℕ) : ℚ) /
      1000000 ≤ (18963915:ℚ) / 1000000 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hp) (by norm_num)
  refine lt_trans (add_lt_add_of_le_of_lt hq (tail_sum ho)) ?_
  norm_num

theorem find_shift (h : (∑ x ∈ range (3*m), average m G x) < 19) :
    ∃ s : Shifts m, score (range (3*m)) G (coloring s) ≤ 18 := by
  unfold average at h
  rw [sum_scaled,sum_comm] at h
  by_contra no
  have each : ∀ s ∈ (univ : Finset (Shifts m)),
      19 ≤ score (range (3*m)) G (coloring s) := by
    intro s _
    by_contra bad
    exact no ⟨s,by omega⟩
  have all := sum_le_sum each
  rw [sum_const,card_univ,smul_eq_mul] at all
  have card : Fintype.card (Shifts m) = 3^m := by
    simp only [Shifts,Color,Fintype.card_fun,Fintype.card_fin]
  rw [card,Nat.mul_comm] at all
  apply (not_le.mpr h)
  rw [le_div_iff₀ (by positivity)]
  unfold score at all
  exact_mod_cast all

end Expectation

theorem start_of_early {m : ℕ} {G : ℕ → ℕ → Prop} (ho : Ordered (3*m) G) (hm : 160 ≤ m)
    (hr : Reduced (range (3*m)) G) (head : (∑ x ∈ range 84, earlyCost m G x) ≤ 18044749) :
    ∃ c : ℕ → Color, score (range (3*m)) G c ≤ 18 := by
  obtain ⟨s,hs⟩ := Expectation.find_shift (Expectation.total ho hm hr head)
  exact ⟨coloring s,hs⟩

end MajorityTournament.Charge
