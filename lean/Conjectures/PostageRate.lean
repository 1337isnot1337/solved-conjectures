import Conjectures.PostageStamps
import Conjectures.PostageSlack

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

omit [DecidableEq E] in
theorem exponent (hh : 0 < h) :
    Fintype.card (Row h E) = h*Fintype.card (Input h E)+1 := by
  rw [← sizes hh]
  simp only [Col,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]

theorem rate [Fintype V] (G : Board h V E) (o : Fin h) (L : V → Cell h E)
    (M : Moduli (Row h E)) (b : ℕ)
    (hc : s + 2*b + 2 ≤ C)
    (hr : (Q+1)*(s*u+C)^Fintype.card (Row h E) ≤ (Q+2)*(s*u)^Fintype.card (Row h E)) :
    (Q+1)*s*(stamps G o L M (u+1) ((s*u)^h+1) b).card ≤
      (Q+2)*Fintype.card V*(s*u)^Fintype.card (Row h E) := by
  have hh := Nat.zero_lt_of_lt o.isLt
  let R := Fintype.card (Row h E)
  let f := Fintype.card (Input h E)
  have hk : s * ((u+1) * ((s*u)^h+1+2*b+1)^f) ≤ (s*u+C)^R := by
    have ha := inflate hh (s*u) C
    dsimp only [R,f]
    rw [← mul_assoc,Nat.mul_succ,exponent hh,pow_succ' (s*u+C),pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (Q+1)*s * (Fintype.card V * ((u+1) * ((s*u)^h+1+2*b+1)^f)) :=
      Nat.mul_le_mul_left _ (stamps_card _ _ _ _ _ _ _)
    _ = Fintype.card V * ((Q+1) * (s * ((u+1)*((s*u)^h+1+2*b+1)^f))) := by ring
    _ ≤ Fintype.card V * ((Q+1)*(s*u+C)^R) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
    _ ≤ Fintype.card V * ((Q+2)*(s*u)^R) := Nat.mul_le_mul_left _ hr
    _ = _ := by dsimp [R];ring

omit [DecidableEq E] in
theorem spread (hh : 2 ≤ h) (hs : 0 < s) (hu : 0 < u)
    (hr : 1 + span h E D ≤ s*u) (hd : D ∣ u) (hf : (Fintype.card (Row h E)).factorial ∣ D)
    (hc : 1 + span h E D ≤ C)
    (hb : (s*u+C)^(h*Fintype.card (Row h E)) ≤ 2*(s*u)^(h*Fintype.card (Row h E))) :
    ∃ M : Moduli (Row h E), Room M s ((s*u)^h+1) (u+1) D ∧
      ((s*u)^Fintype.card (Row h E))^h ≤ M.volume ∧
      M.volume ≤ 2*((s*u)^Fintype.card (Row h E))^h := by
  have hh' : 0 < h := by omega
  let p := (s*u)^h+1
  have hp : 0 < p := Nat.succ_pos _
  have hv : D ∣ p-1 := dvd_pow (dvd_mul_of_dvd_right hd s) hh'.ne'
  let M := grid (Row h E) p D hp hv hf
  have hm (r : Row h E) : p ≤ M.m r ∧ M.m r ≤ p + span h E D :=
    ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right D (idx_lt _ r).le) _⟩
  obtain ⟨hlo,hup⟩ := grid_size (Row h E) hp hv hf
  have hv' : ((s*u)^Fintype.card (Row h E))^h = ((s*u)^h)^Fintype.card (Row h E) := by
    rw [← pow_mul,← pow_mul,mul_comm (Fintype.card (Row h E))]
  rw [hv']
  refine ⟨M,⟨hp,Nat.succ_pos _,hm,?_,?_,cap hu⟩,
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans hlo,hup.trans ?_⟩
  · intro r
    have h : D ∣ M.m r-1 := by
      change D ∣ p + idx _ r * D - 1
      rw [show p + idx _ r * D - 1 = (p-1) + idx _ r * D by omega]
      exact dvd_add hv (dvd_mul_left _ _)
    have he : 1 ≤ M.m r := M.pos r
    rw [← Int.ofNat_one,← Int.ofNat_sub he]
    exact_mod_cast h
  · intro r
    apply (hm r).2.trans
    have hx : s*u+1 ≤ s*(u+1) := by rw [Nat.mul_succ];omega
    exact (show p + span h E D ≤ (s*u)^h + s*u by dsimp [p];omega).trans
      ((gap hh _).trans (Nat.pow_le_pow_left hx _))
  rw [pow_mul,pow_mul] at hb
  refine le_trans (Nat.pow_le_pow_left ?_ _) hb
  have h := inflate hh' (s*u) C
  unfold span at hc
  dsimp [p]
  omega

end
end Postage.Lift
