import Conjectures.UlamMomentCompareRow
import Conjectures.UlamMomentCrossed
import Conjectures.UlamMomentCopied

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ} {s t : Sample n r} {p : Pattern r}

def rowCost (n : ℕ) (p : Pattern r) (u v : Fin K → ℝ) (i : Fin K) :=
  4*(n:ℝ)^points p * weight (u i) (v i) (u i) p

def relief (β : ℝ) (p : Pattern r) :=
  if 0 < copies p ∧ crosses p = 0 then β else 1

def pairBill (R : Fin K → Fin n → Link n) (s t : Sample n r) (i : Fin K) :=
  avg (pairAvg (R i) s t)

def sameBill (R : Fin K → Fin n → Link n) (s t : Sample n r) (i : Fin K) :=
  (rows (R i)).card * avg (sameAvg (R i) s t)

theorem Budget.row_nn (b : Budget A R r u₀ v₀ u v γ β) (p : Pattern r) (i : Fin K) :
    0 ≤ rowCost n p u v i := by
  obtain ⟨x,hx⟩ := b.active i
  exact mul_nonneg (by positivity) (limits_weight_nn (b.regular _ _ hx) p)

theorem Budget.row_bills (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (i : Fin K) {z : ℝ}
    (h : ∀ x ∈ rows (R i), ∀ y ∈ rows (R i),
      corr (R i x) (R i y) p ≤ weight (u i) (v i) (u i) p * z) :
    pairBill R s t i ≤ rowCost n p u v i * z ∧ sameBill R s t i ≤ rowCost n p u v i * z := by
  have pos : (0:ℝ) < (rows (R i)).card := by exact_mod_cast card_pos.mpr (b.active i)
  unfold rowCost
  rw [mul_assoc]
  constructor
  · refine pair_le b.pos b.fit hs ht e (b.active i) ?_
    intro x hx
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (h x hx)
  rw [sameBill,mul_comm ((rows (R i)).card:ℝ),← le_div_iff₀ pos]
  exact same_le b.pos b.fit hs ht e (b.active i) (fun x hx => h x hx x hx)

theorem Budget.full_bill (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (i : Fin K) :
    pairBill R s t i ≤ rowCost n p u v i ∧ sameBill R s t i ≤ rowCost n p u v i := by
  simpa only [mul_one] using b.row_bills hs ht e i (z:=1)
    (fun x hx y hy => by
      rw [mul_one]
      exact corr_le (b.regular i x hx).live (b.regular i y hy) p)

theorem Budget.cross_bill (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) :
    ∃ i, pairBill R s t i ≤ rowCost n p u v i * γ^crosses p ∧
      sameBill R s t i ≤ rowCost n p u v i * γ^crosses p := by
  obtain ⟨i,h⟩ := b.cross
  exact ⟨i,b.row_bills hs ht e i (fun x hx y hy => corr_cross (b.regular i x hx)
    (b.regular i y hy) (e.proper ht) (h y hy) b.gain b.unit)⟩

theorem Budget.reduced_bill (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) :
    ∃ i, pairBill R s t i ≤ rowCost n p u v i * (relief β p * γ^crosses p) := by
  unfold relief
  split
  · next d =>
    obtain ⟨i,h⟩ := b.rare
    rw [d.2,pow_zero,mul_one]
    refine ⟨i,?_⟩
    rw [rowCost,mul_assoc]
    exact pair_le b.pos b.fit hs ht e (b.active i)
      (fun x hx => corr_copy (b.regular i x hx) d.1 (b.regular i) h)
  rw [one_mul]
  obtain ⟨i,h,_⟩ := b.cross_bill hs ht e
  exact ⟨i,h⟩

end
end Ulam.Moment
