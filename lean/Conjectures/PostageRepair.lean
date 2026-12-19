import Conjectures.PostageDigits

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {P : ℕ} {T : Finset ℕ}

def high (T : Finset ℕ) (P b q : ℕ) :=
  T.biUnion fun i => run (↑(i*P)) b q

def repair (T : Finset ℕ) (P h r : ℕ) :=
  digits r (h-1) ∪ high T P (r^(h-1)) (P / r^(h-1)+1)

theorem high_card {b q : ℕ} : (high T P b q).card ≤ T.card*q := by
  calc
    _ ≤ ∑ _ ∈ T, q := card_biUnion_le.trans (sum_le_sum (fun i _ => run_card _ _ _))
    _ = _ := by simp

theorem repair_allowed (pos : Bool) (T : Finset ℕ) (P h r : ℕ) :
    Allowed pos (repair T P h r) := by
  apply (digits_allowed _ _ _).union
  intro hp i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact run_allowed pos (Int.natCast_nonneg _) _ _ hp i hj

theorem repair_card (hh : 0 < h) (hr : 0 < r) (ht : T.card*P ≤ r^h) :
    (repair T P h r).card ≤ h*r + T.card := by
  let b := r^(h-1)
  have hb : 0 < b := pow_pos hr _
  have hu : T.card * (P/b) ≤ r := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = T.card * (P / b * b) := by rw [mul_assoc]
      _ ≤ T.card * P := Nat.mul_le_mul_left _ (Nat.div_mul_le_self P b)
      _ ≤ r^h := ht
      _ = _ := by change r^h = r*r^(h-1);rw [← pow_succ',Nat.sub_add_cancel hh]
  have hl : T.card * (P/b+1) ≤ r+T.card := by rw [Nat.mul_succ];omega
  have he : (h-1)*r+r = h*r := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  exact (card_union_le _ _).trans ((Nat.add_le_add (digits_card _ _) (high_card.trans hl)).trans
    (by omega))

theorem repair_rep (hh : 0 < h) (hr : 0 < r) (hp : 0 < P) (ht : m/P ∈ T) :
    Rep (repair T P h r) h m := by
  let b := r^(h-1)
  have hb : 0 < b := pow_pos hr _
  have hs : P < b*(P/b+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt P hb
    have := Nat.mod_add_div P b
    omega
  have hu : run ↑(m/P*P) b (P/b+1) ⊆ repair T P h r :=
    fun _ hz => mem_union_right _ (mem_biUnion.mpr ⟨_,ht,hz⟩)
  have he := high_digit hb ((Nat.mod_lt m hp).trans hs) hu
    ((digits_cover hr (h-1)).mono subset_union_left le_rfl)
  rw [Nat.sub_add_cancel hh,← Nat.cast_add,Nat.div_add_mod' m P] at he
  exact he

/-- Repair all missed blocks using one common set of lower digits. -/
theorem repair_bound (hh : 0 < h) (hr : 0 < r) (hp : 0 < P) (ht : T.card*P ≤ r^h)
    (ha : Allowed pos A)
    (hc : ∀ m : ℕ, m ≤ n → m/P ∉ T → Rep A h m) :
    F pos h n ≤ A.card + (h*r + T.card) := by
  apply le_trans _ ((card_union_le A (repair T P h r)).trans
    (Nat.add_le_add_left (repair_card hh hr ht) _))
  apply F_le
  refine ⟨ha.union (repair_allowed _ _ _ _ _),?_⟩
  intro i hi
  by_cases hm : i/P ∈ T
  · exact (repair_rep hh hr hp hm).mono (subset_union_right.trans (subset_insert _ _))
  · exact (hc i (by omega) hm).mono (subset_union_left.trans (subset_insert _ _))

end
end Postage
