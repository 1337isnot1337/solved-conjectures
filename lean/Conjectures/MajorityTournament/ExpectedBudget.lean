module

public import Conjectures.MajorityTournament.Budget
public import Conjectures.MajorityTournament.CostCheck
public import Conjectures.MajorityTournament.TransferSum
public import Conjectures.MajorityTournament.LaneBasic
public import Conjectures.MajorityTournament.TailPrefix

/-!
# Applying the finite row checks to an ordered tournament

For a row in one of the later triples, the checked cost at the furthest
possible position bounds the cost needed at its actual position. The
table decreases as the position increases.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge.Expectation
open Finset Rotation Lane

variable {m x : ℕ} {G : ℕ → ℕ → Prop}

private theorem late_tidy {c : ℕ} (hc : c ≤ 2) : tidy (late c) 160 = true := by
  have h := all_ok safe_tables c (by omega)
  exact (Bool.and_eq_true_iff.mp h).1

private theorem late_zero {c i : ℕ} (hc : c ≤ 2) (hi : 160 ≤ i) :
    digit (late c) i = 0 := by
  have h := (Bool.and_eq_true_iff.mp (late_tidy hc)).1
  exact no_high_digit (of_decide_eq_true h) hi

private theorem late_anti {c i j : ℕ} (hc : c ≤ 2) (ij : i ≤ j) :
    digit (late c) j ≤ digit (late c) i := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    by_cases h : j < 160
    · have row := all_ok (Bool.and_eq_true_iff.mp (late_tidy hc)).2 j h
      exact le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp row).2) (ih (by omega))
    rw [late_zero hc (by omega : 160 ≤ j+1)]
    exact Nat.zero_le _

/-- Below the cutoff, the checked table covers the expected row score,
after adding back any discount on outdegree three. -/
theorem row (ho : Ordered (3*m) G) (hr : Reduced (range (3*m)) G)
    (hx : x < 3*m) (hd : deg (range (3*m)) G x < 186) :
    1000000 * (∑ s : Shifts m, rowScore (range (3*m)) G (coloring s) x) ≤
      (paid m G x + disc (deg (range (3*m)) G x)) * 3^m := by
  apply scaled_score ho.toTournament hx hd
  let a := freq m G x 1
  let b := freq m G x 2
  let f := freq m G x 3
  let c := internal G x
  let d := deg (range (3*m)) G x
  have hc : c ≤ 2 := own_le ho.toTournament hx
  have he : d = size a b f c := degree_freq G hx
  have pos : x/3 ≤ reach d b f c := by
    obtain ⟨h1,h2⟩ := ho.profile_bounds hx
    change x/3 ≤ 2*b + 4*f + c at h1
    change 3*(x/3) + c ≤ 2*d at h2
    unfold reach
    omega
  have checked := test_ok checks a b f c d hc he (hr.1 x (mem_range.mpr hx)) hd
  simp only [test,decide_eq_true_eq,← he] at checked
  refine le_trans checked (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _))
  unfold paid
  by_cases small : x < 84
  · rw [ite_eq_left small]
    split
    · exact le_rfl
    exact Nat.min_le_left _ _
  have later : ¬ reach d b f c < 28 := by omega
  rw [ite_eq_right small,ite_eq_right later]
  exact le_trans (Nat.min_le_right _ _) (late_anti hc pos)

/-- One of the two patterns of internal wins occurs in every triple. -/
def blockCost (i : ℕ) :=
  max (digit (late 0) i + digit (late 1) i + digit (late 2) i)
      (digit (late 1) i + digit (late 1) i + digit (late 1) i)

private theorem block_le (ho : Ordered (3*m) G) {i : ℕ} (hi : i < m) :
    (∑ r : Color, laterCost G (3*i+r.val)) ≤ blockCost i := by
  have e (r : ℕ) (hr : r < 3) : laterCost G (3*i+r) =
      digit (late (slots G (3*i+r) i).card) i := by
    rw [laterCost,internal,show (3*i+r)/3 = i by omega]
  rw [Fin.sum_univ_three]
  change laterCost G (3*i+0) + laterCost G (3*i+1) + laterCost G (3*i+2) ≤ _
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide)]
  have patterns := ordered_block ho hi
  dsimp only at patterns
  rcases patterns with ⟨e0,e1,e2⟩ | ⟨e0,e1,e2,_⟩
  · rw [e0,e1,e2]
    exact Nat.le_max_left _ _
  rw [e0,e1,e2]
  exact Nat.le_max_right _ _

private theorem block_zero {i : ℕ} (hi : 160 ≤ i) : blockCost i = 0 := by
  rw [blockCost,late_zero (by decide : 0 ≤ 2) hi,late_zero (by decide : 1 ≤ 2) hi,
    late_zero (by decide : 2 ≤ 2) hi]
  rfl

/-- A kernel-reducible version of the sum starting at triple 28. -/
private def countLate : ℕ → ℕ
  | 0 => 0
  | n+1 => countLate n + blockCost (28+n)

private theorem countLate_eq (n : ℕ) :
    (∑ i ∈ range n, blockCost (28+i)) = countLate n := by
  induction n with
  | zero => simp [countLate]
  | succ n ih => rw [sum_range_succ,ih,countLate]

set_option maxRecDepth 6000 in
private theorem countLate_value : countLate 132 = 279166 := by decide +kernel

theorem later_total (hm : 160 ≤ m) :
    (∑ i ∈ range (m-28), blockCost (28+i)) = 279166 := by
  rw [show m-28 = 132 + (m-160) by omega,sum_range_add,countLate_eq,countLate_value]
  have hz : (∑ i ∈ range (m-160), blockCost (28+(132+i))) = 0 :=
    sum_eq_zero (fun i _ => block_zero (by omega))
  rw [hz,add_zero]

theorem paid_le (ho : Ordered (3*m) G) (hm : 160 ≤ m)
    (head : (∑ x ∈ range 84, earlyCost m G x) ≤ 18044749) :
    (∑ x ∈ range (3*m), paid m G x) ≤ 18044749 + 279166 := by
  rw [show 3*m = 84 + 3*(m-28) by omega,sum_range_add]
  apply Nat.add_le_add
  · apply le_trans _ head
    apply sum_le_sum
    intro x hx
    rw [paid,ite_eq_left (mem_range.mp hx)]
  rw [sum_triples,Fin.sum_univ_eq_sum_range (fun i => ∑ r : Color, paid m G (84+(3*i+r.val)))]
  rw [← later_total hm]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  refine le_trans ?_ (block_le ho (i := 28+i) (by omega))
  apply sum_le_sum
  intro r _
  rw [paid,ite_eq_right (by omega : ¬84+(3*i+r.val) < 84),
    show 84+(3*i+r.val) = 3*(28+i)+r.val by omega]

theorem disc_le (hr : Reduced (range (3*m)) G) :
    (∑ x ∈ range (3*m), disc (deg (range (3*m)) G x)) ≤ 640000 := by
  by_cases hex : ∃ x ∈ range (3*m), deg (range (3*m)) G x = 3
  · obtain ⟨x,hx,hd⟩ := hex
    rw [sum_eq_single x]
    · simp [disc,hd]
    · intro y hy ne
      have hn : deg (range (3*m)) G y ≠ 3 := fun h => ne (hr.2 y hy x hx h hd)
      exact ite_eq_right hn
    exact fun hn => (hn hx).elim
  have hz : (∑ x ∈ range (3*m), disc (deg (range (3*m)) G x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (fun h => hex ⟨x,hx,h⟩)
  rw [hz]
  exact Nat.zero_le _

end MajorityTournament.Charge.Expectation
