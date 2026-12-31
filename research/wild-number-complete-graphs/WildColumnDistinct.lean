import WildColumnFlip
import Mathlib.Tactic.FinCases

/-! # Recovering the relabelling from within-team pairs -/

namespace WildExchange.Pairs
open Cyclic

abbrev Tag := Layer × Fin 10 × Block

private def actOn (w : Tag) := row (w.2.1,w.2.2,0)
private def beforeChange (j : Layer) (x : Block) := name template (some (x,j))
private def labelAt (w : Tag) (i : Block) := beforeChange w.1 ((actOn w).symm i)

/- Comparing any two images amounts to checking one affine change
of coordinates between two of the three original teams. -/
set_option maxHeartbeats 80000000 in
private theorem rigidity (i j : Layer) (a b : Block)
    (h : ∀ x y : Block, beforeChange i x = beforeChange i y ↔
      beforeChange j (a*x+b) = beforeChange j (a*y+b)) :
    i = j ∧ a = 1 ∧ b = 0 := by
  revert h b a j i
  decide +kernel

open Fin.CommRing in
private theorem rigid (u v : Tag)
    (eq : ∀ i k, labelAt u i = labelAt u k ↔ labelAt v i = labelAt v k) :
    u = v := by
  let w : Block := [1,6,4,3,9,2,8,7,5,10][v.2.1.val]?.getD 0
  let a := w*u.2.1.succ
  let b := w*(u.2.2-v.2.2)
  have affine (x : Block) : (actOn v).symm (actOn u x) = a*x+b := by
    change w*(u.2.1.succ*x+u.2.2-v.2.2) = _
    unfold a b
    ring
  have rel (x y) : beforeChange u.1 x = beforeChange u.1 y ↔
      beforeChange v.1 (a*x+b) = beforeChange v.1 (a*y+b) := by
    simpa only [labelAt,Equiv.symm_apply_apply,affine] using eq (actOn u x) (actOn u y)
  obtain ⟨j,f,g⟩ := rigidity _ _ _ _ rel
  have iden (x) : u.2.1.succ*x+u.2.2 = v.2.1.succ*x+v.2.2 := by
    change actOn u x = actOn v x
    apply (actOn v).symm.injective
    rw [Equiv.symm_apply_apply,affine,f,g,one_mul,add_zero]
  have zero : u.2.2 = v.2.2 := by simpa only [mul_zero,zero_add] using iden 0
  have one : u.2.1.succ = v.2.1.succ := by
    simpa only [mul_one,zero,add_left_inj] using iden 1
  exact Prod.ext j (Prod.ext (Fin.succ_inj.mp one) zero)

def pre (x : Choice) (j : Layer) := sign x.1 j-x.2.1

def tag (x : Choice) (j : Layer) : Tag :=
  let k := pre x j
  (k,x.2.2.1,get x.2.2.2 k)

private theorem name_at (x : Choice) (j i) :
    name (applyAt x) (some (i,j)) = labelAt (tag x j) i := rfl

private theorem unique {x y : Choice} (eq : ∀ j, tag x j = tag y j) : x = y := by
  have recovered : ∀ b c : Bool, ∀ h k : Layer,
      (∀ j, sign b j-h = sign c j-k) → b = c ∧ h = k := by decide +kernel
  have hb := recovered x.1 y.1 x.2.1 y.2.1 (fun j => congrArg Prod.fst (eq j))
  have same : ∀ j, pre x j = pre y j := fun j => congrArg Prod.fst (eq j)
  have mult : x.2.2.1 = y.2.2.1 := congrArg (fun p : Tag => p.2.1) (eq 0)
  have tr (j) : get x.2.2.2 j = get y.2.2.2 j := by
    have a := congrArg (fun p : Tag => p.2.2) (eq (sign x.1 (j+x.2.1)))
    simp only [tag,← same] at a
    have cancel : ∀ u v : Layer, u+v-v = u := by decide
    simp only [pre,twice,cancel] at a
    exact a
  exact Prod.ext hb.1 (Prod.ext hb.2 (Prod.ext mult
    (Prod.ext (tr 0) (Prod.ext (tr 1) (tr 2)))))

theorem distinct {x y : Choice}
    (same : ∀ a b, name (applyAt x) a = name (applyAt x) b ↔
      name (applyAt y) a = name (applyAt y) b) : x = y := by
  apply unique
  intro j
  apply rigid
  intro i k
  simpa only [name_at] using same (some (i,j)) (some (k,j))

end WildExchange.Pairs
