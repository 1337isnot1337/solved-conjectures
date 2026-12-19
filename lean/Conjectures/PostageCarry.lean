import Conjectures.PostageRoom

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

def Bounded (M : Moduli (Row h E)) (z : Row h E → ℤ) :=
  ∀ i, 0 ≤ z i ∧ z i < M.m i

def remainder (M : Moduli (Row h E)) (z : Row h E → ℤ) (n : ℕ) (a : E) (o : Fin h) :=
  (n:ℝ) / M.volume - h - ∑ i ∈ univ.erase o, M.frac z (port a i)

omit [DecidableEq E] in
theorem Bounded.unit (hz : Bounded M z) (i : Row h E) :
    0 ≤ M.frac z i ∧ M.frac z i < 1 := by
  obtain ⟨hl,hu⟩ := hz i
  rw [Moduli.frac]
  refine ⟨div_nonneg (by exact_mod_cast hl) (M.real_pos i).le,?_⟩
  rw [div_lt_one (M.real_pos i)]
  exact_mod_cast hu

omit [DecidableEq E] in
theorem carry (hh : 2 ≤ h) (hz : Bounded M z) (n : ℕ) (a : E) (o : Fin h) :
    ((n/M.volume:ℕ):ℤ) - h - h < ⌊remainder M z n a o⌋ ∧
    ⌊remainder M z n a o⌋ ≤ ((n/M.volume:ℕ):ℤ) - h := by
  have hc : (univ.erase o).card = h-1 := by simp
  have hn : (univ.erase o).Nonempty := card_pos.mp (by rw [hc];omega)
  have ht := sum_lt_sum_of_nonempty hn (fun i _ => (hz.unit (port a i)).2)
  rw [sum_const,hc,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),Nat.cast_one] at ht
  have hl : 0 ≤ ∑ i ∈ univ.erase o, M.frac z (port a i) :=
    sum_nonneg (fun i _ => (hz.unit _).1)
  have hu : (n:ℝ) / M.volume < ((n/M.volume:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ M.real_vol,add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=n) M.vol_pos)
  have hv : ((n/M.volume:ℕ):ℝ) ≤ (n:ℝ) / M.volume := Nat.cast_div_le
  rw [Int.lt_iff_add_one_le,Int.le_floor,Int.floor_le_iff]
  unfold remainder
  simp only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast]
  constructor <;> linarith

omit [DecidableEq E] in
theorem Room.fee (hm : Room M s p q D) (hs : Suitable G pos s)
    (hx : ∀ i, x i < q) (e : Fin h → V) (o : Fin h) :
    |(p:ℝ) * ∑ r, M.frac (net G o q e x) r| ≤ (charge h E D:ℝ) := by
  have hb := M.approx hm.near (hm.net_bound hs hx e o)
  have hz : (∑ r, re (net G o q e x) r) = 0 := by
    simp only [re,← Int.cast_sum,net_sum,Int.cast_zero]
  rw [hz,sub_zero] at hb
  simp only [Nat.cast_mul] at hb
  simp only [charge,Nat.cast_mul]
  exact hb

end
end Postage.Lift
