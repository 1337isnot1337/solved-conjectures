import Conjectures.SumCurveLiftPrice

namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

omit [DecidableEq E] in
theorem volume_bound (hh : 0 < h) (hm : Room M s ((s*u)^h+1) q D)
    (hc : 1 + span h E D ≤ C)
    (hu : (n+5)*(s*u+C)^(h*Fintype.card (Row h E)) ≤
      (n+6)*(s*u)^(h*Fintype.card (Row h E))) :
    (n+5)*M.volume ≤ (n+6)*((s*u)^Fintype.card (Row h E))^h := by
  rw [← pow_mul,mul_comm (Fintype.card (Row h E))]
  apply le_trans _ hu
  apply Nat.mul_le_mul_left
  rw [pow_mul]
  have hv : ∀ i, M.m i ≤ (s*u+C)^h := fun i =>
    (hm.near i).2.trans ((show (s*u)^h+1+span h E D ≤ (s*u)^h+C by omega).trans
      (inflate hh _ _))
  simpa only [prod_const,card_univ,Moduli.volume] using
    (prod_le_prod (s:=univ) (fun i _ => hv i))

theorem cost_bound (hh : 0 < h)
    (hc : s + 2*b + 2 ≤ C)
    (hr : (Q+1)*(s*u+C)^Fintype.card (Row h E) ≤ (Q+2)*(s*u)^Fintype.card (Row h E)) :
    (Q+1)*s*Fintype.card (Decor h ((s*u)^h+1) b (u+1) E) ≤
      (Q+2)*(s*u)^Fintype.card (Row h E) := by
  simp only [Decor,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  rw [mul_assoc]
  apply le_trans _ hr
  apply Nat.mul_le_mul_left
  have ha := inflate hh (s*u) C
  rw [← mul_assoc,Nat.mul_succ,exponent hh,pow_succ' (s*u+C),pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem realize {P : (Fin h → V) → Prop}
    (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G true s) (hp : charge h E D ≤ p)
    (hg : GoodOn G s P (n/M.volume)) :
    ∃ (e : Fin h → V) (d : Fin h → Decor h p (width h E D H) q E),
      P e ∧ (∑ i, stamp G o L M q p (width h E D H) (e i) (d i)) = n := by
  obtain ⟨e,x,X,he,hx,hX,hv⟩ := hit hh hl hm hs hp hg
  let b := width h E D H
  let d (i : Fin h) : Decor h p b q E :=
    (⟨x i,hx i⟩,fun j => ⟨(block X i j + b).toNat,by
      have h : Window p b (block X i j) := hX (some (i,j))
      unfold Window at h
      omega⟩)
  refine ⟨e,d,he,?_⟩
  apply Eq.trans _ hv
  apply sum_congr rfl
  intro i _
  have hu : (fun j => ((d i).2 j).val - (b:ℤ)) = block X i := by
    funext j
    have h : Window p b (block X i j) := hX (some (i,j))
    unfold Window at h
    dsimp [d]
    omega
  exact congrArg (value G o L M q (e i) (x i)) hu

end
end SumCurve.Lifting
