import Conjectures.FourierInfoResult

/-! The sum of the recorded lists and the endpoint of the walk. -/

namespace FourierDim.Info
open Finset
noncomputable section

def av {X : Type} [Fintype X] (p f : X → ℝ) := ∑ i, p i * f i

def Tape (Y : Type) (q : ℕ) : ℕ → Type
  | 0 => Unit
  | t+1 => Tape Y q t × (Fin q → Y)

instance tape_fintype {Y : Type} [Fintype Y] {q : ℕ} :
    (t : ℕ) → Fintype (Tape Y q t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t+1 => by
    letI := tape_fintype (Y:=Y) (q:=q) t
    exact inferInstanceAs (Fintype (Tape Y q t × (Fin q → Y)))

instance tape_ne {Y : Type} [Nonempty Y] {q : ℕ} :
    (t : ℕ) → Nonempty (Tape Y q t)
  | 0 => ⟨()⟩
  | t+1 => by
    let := tape_ne (Y:=Y) (q:=q) t
    exact inferInstanceAs (Nonempty (Tape Y q t × (Fin q → Y)))

variable {X Y G : Type} [AddCommGroup G] {q : ℕ}

def tSum (e : Y → G) : (t : ℕ) → Tape Y q t → G
  | 0, _ => 0
  | t+1, (a,b) => tSum e t a + ∑ i, e (b i)

def oSum (a : X → G) (e : Y → G) : (t : ℕ) → Obs X Y q t → G
  | 0, x => a x
  | t+1, (v,w) => oSum a e t v + ∑ i, e (w i)

def flat (X : Type) [Fintype X] (_ : X) := (Fintype.card X : ℝ)⁻¹

theorem tape_card [Fintype Y] (t : ℕ) :
    Fintype.card (Tape Y q t) = Fintype.card Y ^ (q*t) := by
  induction t with
  | zero => exact (Fintype.card_unit.trans (by simp))
  | succ t ih =>
    change Fintype.card (Tape Y q t × (Fin q → Y)) = _
    rw [Fintype.card_prod, ih, Fintype.card_fun, Fintype.card_fin, Nat.mul_succ, pow_add]

theorem flat_prod [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    av (flat (X × Y)) f = av (flat Y) (fun y => av (flat X) (fun x => f (x,y))) := by
  simp only [av,flat,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_sum,← mul_assoc]
  rw [sum_comm, Fintype.sum_prod_type]

end
end FourierDim.Info
