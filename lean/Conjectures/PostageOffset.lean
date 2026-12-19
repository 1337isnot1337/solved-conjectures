import Conjectures.PostagePrepare
import Conjectures.PostageCodec

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

def atSlot (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ)
    (a : E) : ℕ :=
  match G.row a v with
  | none => 0
  | some i => (if i = o then G.slot a v * q^h else 0) + q^i.val * k

def offset (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ) :
    Row h E → ℤ
  | none => -∑ a, (atSlot G o q v k a:ℤ)
  | some (.inl (a,j)) => if j = o then atSlot G o q v k a else 0
  | some (.inr _) => 0

def net (G : Board h V E) (o : Fin h) (q : ℕ) (e : Fin h → V) (x : Fin h → ℕ) :=
  ∑ i, offset G o q (e i) (x i)

omit [DecidableEq E] in
theorem offset_sum (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ) :
    (∑ r, offset G o q v k r) = 0 := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,offset]

omit [DecidableEq E] in
theorem net_sum (G : Board h V E) (o : Fin h) (q : ℕ) (e : Fin h → V)
    (x : Fin h → ℕ) : (∑ r, net G o q e x r) = 0 := by
  simp only [net,Finset.sum_apply]
  rw [sum_comm]
  simp only [offset_sum,sum_const_zero]

omit [DecidableEq E] in
theorem port_net {l : ℕ} (he : Fits G a e) (hs : ∀ i, G.slot a (e i) = l)
    (o : Fin h) (q : ℕ) (x : Fin h → ℕ) (j : Fin h) :
    net G o q e x (port a j) =
      if j = o then ((l*q^h + ∑ i, q^i.val*x i:ℕ):ℤ) else 0 := by
  by_cases hj : j = o
  · subst j
    simp [net,Finset.sum_apply,port,offset,atSlot,he.1,hs,sum_add_distrib]
  simp [net,Finset.sum_apply,port,offset,hj]

end
end Postage.Lift
