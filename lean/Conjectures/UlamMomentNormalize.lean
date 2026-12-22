import Conjectures.UlamMomentCharge
import Conjectures.UlamMomentDiagonal

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}
    {u₀ v₀ : ℝ} {u v : Fin K → ℝ} {γ β : ℝ} {s t : Sample n r} {p : Pattern r}

theorem prod_discount {f g : Fin K → ℝ} {d : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i)
    (one : ∃ i, f i ≤ g i * d) : ∏ i, f i ≤ (∏ i, g i)*d := by
  obtain ⟨i,k⟩ := one
  rw [← prod_erase_mul _ f (mem_univ i),← prod_erase_mul _ g (mem_univ i),mul_assoc]
  exact mul_le_mul (prod_le_prod₀ (fun j _ => hf j) (fun j _ => h j))
    k (hf i) (prod_nonneg fun j _ => (hf j).trans (h j))

def pairs (R : Fin K → Fin n → Link n) (s t : Sample n r) :=
  ∏ i, pairBill R s t i

def charge (R : Fin K → Fin n → Link n) (s t : Sample n r) (l : Fin K) :=
  ∏ i, if i = l then sameBill R s t i else pairBill R s t i

theorem Budget.pairs_le (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) :
    pairs R s t ≤ (∏ i, rowCost n p u v i) * (relief β p * γ^crosses p) :=
  prod_discount (fun _ => pair_nn _ _ _) (fun i => (b.full_bill hs ht e i).1)
    (b.reduced_bill hs ht e)

theorem Budget.charge_le (b : Budget A R r u₀ v₀ u v γ β)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (l : Fin K) :
    charge R s t l ≤ (∏ i, rowCost n p u v i) * γ^crosses p := by
  unfold charge
  apply prod_discount
  · intro i
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (same_nn _ _ _)
    exact pair_nn _ _ _
  · intro i
    have a := b.full_bill hs ht e i
    split
    · exact a.2
    exact a.1
  obtain ⟨i,g,h⟩ := b.cross_bill hs ht e
  exact ⟨i,by split <;> assumption⟩

theorem pairs_eq (R : Fin K → Fin n → Link n) (s t : Sample n r) :
    avg (fun ω => ∏ i, overlap (localFactor R ω) s t i) = pairs R s t :=
  avg_coords univ (fun i => pairAvg (R i) s t)

theorem charge_eq (R : Fin K → Fin n → Link n) (s t : Sample n r) (l : Fin K) :
    (rows (R l)).card * avg (fun ω =>
      (∏ i ∈ univ.erase l, overlap (localFactor R ω) s t i) *
        diagonal (localFactor R ω) s t l) = charge R s t l := by
  let f (i : Fin K) (σ : Move n) :=
    if i = l then ((rows (R i)).card:ℝ) * sameAvg (R i) s t σ else pairAvg (R i) s t σ
  have g (ω : Alignment n K) :
      (∏ i, f i (ω i)) = ((rows (R l)).card:ℝ) *
        ((∏ i ∈ univ.erase l, overlap (localFactor R ω) s t i) *
          diagonal (localFactor R ω) s t l) := by
    rw [← prod_erase_mul _ _ (mem_univ l)]
    have e : (∏ i ∈ univ.erase l, f i (ω i)) =
        ∏ i ∈ univ.erase l, overlap (localFactor R ω) s t i := by
      refine prod_congr rfl ?_
      intro i h
      unfold f
      rw [ite_eq_right (mem_erase.mp h).1]
      rfl
    rw [e,show f l (ω l) = _ from ite_eq_left rfl,mul_left_comm]
    rfl
  rw [← avg_mul]
  simp_rw [← g]
  rw [avg_coords univ f,charge]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = l <;> simp [h,f,sameBill,pairBill,avg_mul]

end
end Ulam.Moment
