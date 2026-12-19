import Conjectures.PostageOffset

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

def span (h : ℕ) (E : Type) [Fintype E] (D : ℕ) := Fintype.card (Row h E)*D
def cost (h : ℕ) (E : Type) [Fintype E] := (Fintype.card E+1) * 2^h
def charge (h : ℕ) (E : Type) [Fintype E] (D : ℕ) :=
  Fintype.card (Row h E)*(span h E D*(h*cost h E))

structure Room (M : Moduli (Row h E)) (s p q D : ℕ) : Prop where
  pos : 0 < p
  base : 0 < q
  near : ∀ r, p ≤ M.m r ∧ M.m r ≤ p + span h E D
  div : ∀ r, (D:ℤ) ∣ (M.m r:ℤ)-1
  slots : ∀ r, M.m r ≤ (s*q)^h
  cap : (s*q)^h ≤ 2^h*p

omit [Fintype E] [DecidableEq E] in
theorem slot_bound (hs : Suitable G pos s) (hq : 0 < q) (hk : k < q)
    (v : V) (o : Fin h) (a : E) : atSlot G o q v k a ≤ (s*q)^h := by
  rw [atSlot,mul_pow]
  cases G.row a v with
  | none => exact Nat.zero_le _
  | some i =>
    have ht := Nat.mul_le_mul_right (q^h) (show G.slot a v + 1 ≤ s^h from hs.2 a v)
    rw [add_mul,one_mul] at ht
    have hd := digit_small (i:=i) hq hk
    change (if i = o then G.slot a v * q^h else 0) + q^i.val * k ≤ _
    split <;> omega

omit [DecidableEq E] in
theorem Room.offset_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    (hk : k < q) (v : V) (o : Fin h) (r : Row h E) :
    (offset G o q v k r).natAbs ≤ cost h E*p := by
  have ha (a : E) := (slot_bound hs hm.base hk v o a).trans hm.cap
  have he : cost h E*p = Fintype.card E * (2^h*p) + 2^h*p := by rw [cost,add_mul,one_mul,
      add_mul,mul_assoc]
  rw [he]
  rcases r with _| (⟨a,j⟩|l)
  · simp only [offset,Int.natAbs_neg,← Nat.cast_sum,Int.natAbs_natCast]
    refine le_trans ?_ (Nat.le_add_right _ _)
    simpa using sum_le_sum (s:=univ) (fun a _ => ha a)
  · by_cases hj : j = o
    · simp only [offset,hj,ite_true,Int.natAbs_natCast]
      exact (ha a).trans (Nat.le_add_left _ _)
    simp [offset,hj]
  simp [offset]

omit [DecidableEq E] in
theorem Room.net_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    {x : Fin h → ℕ} (hx : ∀ i, x i < q) (e : Fin h → V) (o : Fin h) (r : Row h E) :
    |re (net G o q e x) r| ≤ ((h*cost h E:ℕ):ℝ)*p := by
  simp only [re,net,Finset.sum_apply,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ((h*cost h E:ℕ):ℝ)*p = ∑ _ : Fin h, ((cost h E*p:ℕ):ℝ) := by
    simp [mul_assoc]
  rw [he]
  apply sum_le_sum
  intro i _
  simpa using (Nat.cast_le (α:=ℝ)).mpr (hm.offset_bound hs (hx i) (e i) o r)

end
end Postage.Lift
