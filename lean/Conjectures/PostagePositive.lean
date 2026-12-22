import Conjectures.PostageExact

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

def budget (A : Cell h E) := norm A * 2 + cost h E

def barrier (A : Cell h E) (D b : ℕ) :=
  b + Fintype.card (Row h E)*(span h E D * budget A)

omit [DecidableEq E] in
theorem Room.row_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    (hk : k < q) {X : Input h E → ℤ} (hX : ∀ t, Window p b (X t))
    (hb : b ≤ p) (A : Cell h E) (v : V) (r : Row h E) :
    |re (act A X + offset G o q v k) r| ≤ (budget A:ℝ)*p := by
  have hu : |re (act A X) r| ≤ (norm A:ℝ) * (2*p) := by
    rw [← ran_int]
    exact ran_bound A (by positivity) (fun t => (hX t).small hb) r
  have hv : |re (offset G o q v k) r| ≤ (cost h E:ℝ)*p := by
    simpa [re] using (Nat.cast_le (α:=ℝ)).mpr (hm.offset_bound hs hk v o r)
  have he : re (act A X + offset G o q v k) r =
      re (act A X) r + re (offset G o q v k) r := by simp [re]
  rw [he,budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

omit [DecidableEq E] in
theorem Layout.row_sum (hl : Layout G o L) (q k : ℕ) (v : V) (X : Input h E → ℤ) :
    (∑ r, re (act (L v) X + offset G o q v k) r) = (X none:ℝ) := by
  have he : re (act (L v) X + offset G o q v k) =
      ran (L v) (re X) + re (offset G o q v k) := by
    ext r
    rw [ran_int]
    simp [re]
  rw [he]
  simp only [Pi.add_apply,sum_add_distrib,hl.total,re,← Int.cast_sum,offset_sum,
    Int.cast_zero,add_zero]

theorem Layout.positive (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G pos s) (hk : k < q) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) (v : V)
    (hp : barrier (L v) D b ≤ p) (hv : 0 ≤ G.mark v) :
    0 ≤ value G o L M q v k X := by
  have hb : b ≤ p := (Nat.le_add_right _ _).trans hp
  have ht := abs_le.mp (M.approx hm.near (hm.row_bound (o:=o) hs hk hX hb (L v) v))
  rw [hl.row_sum] at ht
  have ha : (b:ℝ) + Fintype.card (Row h E)*(span h E D*(budget (L v):ℝ)) ≤ (p:ℝ) := by
    unfold barrier at hp
    exact_mod_cast hp
  have hz : -(b:ℝ) ≤ (X none:ℝ) := by exact_mod_cast (hX none).1
  have hr : (-1:ℝ) ≤ (M.pack (act (L v) X + offset G o q v k):ℝ)/M.volume := by
    rw [M.packed]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm.pos : 0 < (p:ℝ))
    linarith
  rw [le_div_iff₀ M.real_vol,neg_one_mul] at hr
  have hc : -(M.volume:ℤ) ≤ M.pack (act (L v) X + offset G o q v k) := by exact_mod_cast hr
  rw [value,mul_add,mul_one]
  linarith [mul_nonneg (Int.natCast_nonneg M.volume) hv]

end
end Postage.Lift
