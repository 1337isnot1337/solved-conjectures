import Conjectures.PostageFrame
import Conjectures.PostageUsable
import Conjectures.PostageSlack

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

open Filter

theorem size_eq : Fintype.card (Digit T n)^h = n^Fintype.card (Cell h T) := by
  unfold Digit Cell
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,mul_comm]

def code (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hp : 0 < n) (hd : Distinguish p ℓ) : Code h T (Digit T n) where
  q := M.volume
  mark := mark P o f ℓ M
  good := usable T h n
  pos := by unfold Digit;rw [Fintype.card_fun,Fintype.card_fin]; exact pow_pos hp _
  size := by rw [size_eq]; exact (Nat.pow_le_pow_left (by omega) _).trans hf.size.1
  recover := fun a _ _ hx _ he => mark_inj hs hf hn hn' hd a (good_iff.mp hx) he

theorem dense_cost {Q g m u : ℕ}
    (hm : (3*Q+2)*m ≤ (3*Q+2+1)*u) (hu : (3*Q+2)*u ≤ (3*Q+2+1)*g) :
    Q*m ≤ (Q+1)*g := by
  let R := 3*Q+2
  have hn : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = Q * (R*(R*m)) := by ring
    _ ≤ Q * (R*((R+1)*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = Q*(R+1)*(R*u) := by ring
    _ ≤ Q*(R+1)*((R+1)*g) := Nat.mul_le_mul_left _ hu
    _ = Q*(R+1)^2*g := by ring
    _ ≤ (Q+1)*R^2*g := Nat.mul_le_mul_right g (Code.cost Q)
    _ = _ := by ring

theorem special (P : Pair T) (hh : 0 < h) (hd : Dirichlet) (Q : ℕ) :
    ∃ (n : ℕ) (A : Code h T (Digit T n)), 2 ≤ n ∧ A.Dense Q ∧
    ∀ (x y : Fin n) (u v : Tail T n),
      A.mark P.l (attach x u) - A.mark P.r (attach y v) =
      A.mark P.l (attach y u) - A.mark P.r (attach x v) := by
  let o : Fin h := ⟨0,hh⟩
  obtain ⟨f,D,H,hs⟩ := free P o
  let R := 3*Q+2
  let C := Fintype.card (Cell h T)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Lift.slack (H+1+C*D) C (R-1))
  obtain ⟨p,hp,hprime,M,hf⟩ := frames (T:=T) o hd hs.1 hs.2.1 hs.2.2.1
    (b + (R+1)*h^2 + H+2)
  let n := p-(H+1)
  have he : p = n+(H+1) := by dsimp [n];omega
  have hn : 2 ≤ n := by omega
  obtain ⟨ℓ,hl⟩ := exponents hprime (show n < p by omega)
  let A := code hs hf (by omega : n+H ≤ p) (by omega) (by omega) hl
  refine ⟨n,A,hn,?_,symmetric _ _ _ _ _⟩
  apply dense_cost (u:=Fintype.card (Digit T n)^h) _ (plenty hh (show (R+1)*h^2 ≤ n by omega))
  rw [size_eq]
  have hv := hb n (by omega)
  apply le_trans (Nat.mul_le_mul_left R hf.size.2)
  change R*(p+C*D)^C ≤ (R+1)*n^C
  rw [show p+C*D = n+(H+1+C*D) by omega]
  rw [show R-1+1 = R by dsimp [R],show R-1+2 = R+1 by dsimp [R]] at hv
  exact hv

end
end Postage.Signed
