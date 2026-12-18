module

public import Conjectures.MajorityTournament.WeightData
public import Conjectures.MajorityTournament.Transfer

/-!
# Verifying the weight and transfer tables

The pair checks establish symmetry and the absence of adjustments within
a triple. For transfers it suffices to compare adjacent degree entries.
The tables use millionths of a score unit.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Finset

private def edgeCheck (x y : ℕ) : Bool :=
  decide (weights x y = weights y x ∧
    (x/3 = y/3 → weights x y = 0) ∧ weights x y < 200000)

private def transferCheck (x k d : ℕ) : Bool :=
  decide ((x < k → transfers x k d = 0) ∧
    (d < 43 → transfers x k (d+1) ≤ transfers x k d) ∧ transfers x k d < 300000)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem edges_checked : all 84 (fun x => all 84 (edgeCheck x)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem transfers_checked :
    all 86 (fun x => all 2 (fun j => all 44 (transferCheck x (j+1)))) = true := by
  decide +kernel

private theorem edge_fact {x y : ℕ} (hx : x < 84) (hy : y < 84) :
    weights x y = weights y x ∧
    (x/3 = y/3 → weights x y = 0) ∧ weights x y < 200000 :=
  of_decide_eq_true (all_ok (all_ok edges_checked x hx) y hy)

private theorem transfer_fact {x k d : ℕ} (hx : x < 86) (hk : k ∈ ({1,2} : Finset ℕ))
    (hd : d ≤ 43) :
    (x < k → transfers x k d = 0) ∧
    (d < 43 → transfers x k (d+1) ≤ transfers x k d) ∧ transfers x k d < 300000 := by
  simp only [mem_insert,mem_singleton] at hk
  have e := all_ok (all_ok (all_ok transfers_checked x hx) (k-1) (by omega)) d (by omega)
  rw [show k-1+1 = k by omega] at e
  exact of_decide_eq_true e

theorem weights_ok : WeightsOK weights transfers := by
  constructor
  · exact fun _ hx _ hy => (edge_fact hx hy).1
  · exact fun _ hx _ hy => (edge_fact hx hy).2.1
  · exact fun _ hx _ hy => (edge_fact hx hy).2.2
  · exact fun x hx _ hk _ hd => (transfer_fact (by omega : x < 86) hk hd).1
  · intro x hx k hk d hd e he
    induction d with
    | zero => rw [show e = 0 by omega]
    | succ d ih =>
      by_cases eq : e = d+1
      · rw [eq]
      have step := (transfer_fact (by omega : x < 86) hk (by omega : d ≤ 43)).2.1 (by omega)
      exact le_trans step (ih (by omega) (by omega))
  exact fun _ hx _ hk _ hd => (transfer_fact hx hk hd).2.2

/-- Upper bound for the sum of the three ceilings in a weighted triple. -/
def blockCeiling (i : ℕ) : ℕ :=
  max (ceiling (3*i) 0 + ceiling (3*i+1) 1 + ceiling (3*i+2) 2)
      (ceiling (3*i) 1 + ceiling (3*i+1) 1 + ceiling (3*i+2) 1)

private def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTo f n + f n

private theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f i) = sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sum_range_succ,ih,sumTo]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem weight_value : sumTo (fun x => sumTo (weights x) 84) 84 = 57259560 := by
  decide +kernel

theorem weight_total : (∑ x ∈ range 84, ∑ y ∈ range 84, weights x y) = 57259560 := by
  simp only [sumTo_eq]
  exact weight_value

theorem ceiling_total : (∑ i ∈ range 28, blockCeiling i) = 46674529 := by
  rw [sumTo_eq]
  decide +kernel

end MajorityTournament.Charge
