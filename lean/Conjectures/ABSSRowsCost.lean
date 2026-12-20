import Conjectures.ABSSRowsCharge
import Conjectures.ABSSRowsCross
import Conjectures.ABSSRowsColumn

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section



def charge (b d m M K : ℝ) :=
  selfCost b d m + M^2*rowCost b d m + 2*M^2*d*rowCost b d m +
    M^2*tiny b K + M^3*tiny b K

structure Budget (B d p K : ℝ) (b : ℕ) : Prop where
  pb : 0 < b
  pB : 0 < B
  pp : 0 < p
  hd : 0 ≤ d
  short : 8*(b:ℝ) ≤ p*B/2
  few : 10*d ≤ p*B/2
  fee : 8*(4*(b:ℝ))*charge b d (p*B/2) (2*B) K ≤ 1

theorem charge_nn {b d m M K : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hm : 0 ≤ m) (hM : 0 ≤ M) :
    0 ≤ charge b d m M K := by
  unfold charge selfCost rowCost tiny
  positivity

theorem charge_mono {b d m n M K : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hm : 0 < m)
    (lo : m ≤ n) (hi : n ≤ M) : charge b d n n K ≤ charge b d m M K := by
  have hn := hm.trans_le lo
  have hM := hn.trans_le hi
  have a : selfCost b d n ≤ selfCost b d m := by
    unfold selfCost
    gcongr
  have row : rowCost b d n ≤ rowCost b d m := by
    unfold rowCost
    gcongr
  have z : 0 ≤ rowCost b d n := by unfold rowCost; positivity
  have t : 0 ≤ tiny b K := by unfold tiny; positivity
  unfold charge
  gcongr

theorem Budget.enough {B d p K n : ℝ} {b : ℕ} (h : Budget B d p K b)
    (lo : p*B/2 ≤ n) (hi : n ≤ 2*B) :
    8*(4*(b:ℝ))*charge b d n n K ≤ 1 := by
  have := h.pp
  have := h.pB
  exact (mul_le_mul_of_nonneg_left (charge_mono (Nat.cast_nonneg _) h.hd
    (by positivity) lo hi) (by positivity)).trans h.fee
end
end ABSS.Rows
