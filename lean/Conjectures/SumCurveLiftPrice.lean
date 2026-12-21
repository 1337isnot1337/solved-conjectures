import Conjectures.PostageLifting
import Conjectures.SumCurveLiftWitness

namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

abbrev Decor (h p b q : ℕ) (E : Type) :=
  Fin q × (Input h E → Fin (p+2*b+1))

def stamp (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (q p b : ℕ) (v : V) (d : Decor h p b q E) := param G o L M q p b (v,d)

theorem high (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G pos s) (hk : k < q) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) (v : V)
    (hp : barrier (L v) D b ≤ p) :
    value G o L M q v k X ≤ M.volume * (G.mark v + 3) := by
  have hb : b ≤ p := (Nat.le_add_right _ _).trans hp
  have ht := abs_le.mp (M.approx hm.near (hm.row_bound (o:=o) hs hk hX hb (L v) v))
  rw [hl.row_sum] at ht
  have ha : (b:ℝ) + Fintype.card (Row h E)*(span h E D*(budget (L v):ℝ)) ≤ (p:ℝ) := by
    unfold barrier at hp
    exact_mod_cast hp
  have hz : (X none:ℝ) ≤ p+(b:ℝ) := by exact_mod_cast (hX none).2
  have hr : (M.pack (act (L v) X + offset G o q v k):ℝ)/M.volume ≤ (2:ℝ) := by
    rw [M.packed]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm.pos : 0 < (p:ℝ))
    linarith
  rw [div_le_iff₀ M.real_vol] at hr
  have hc : M.pack (act (L v) X + offset G o q v k) ≤ 2*(M.volume:ℤ) := by exact_mod_cast hr
  rw [value]
  linarith

theorem bounds (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G true s) (hp : ∀ v, barrier (L v) D b ≤ p)
    (v : V) (d : Decor h p b q E) :
    0 ≤ stamp G o L M q p b v d ∧
      stamp G o L M q p b v d ≤ M.volume * (G.mark v + 3) := by
  have hx (t : Input h E) : Window p b ((d.2 t).val - (b:ℤ)) := by
    have := (d.2 t).isLt
    unfold Window
    omega
  exact ⟨hl.positive hm hs d.1.isLt hx v (hp v) (hs.1 rfl v),
    high hl hm hs d.1.isLt hx v (hp v)⟩

end
end SumCurve.Lifting
