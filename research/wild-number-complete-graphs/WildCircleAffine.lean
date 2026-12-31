import WildCircle
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Equiv.Option
import Mathlib.Logic.Equiv.Prod

/-!
# A small group of relabellings

On rows use all affine permutations modulo 11. On the three layers
use translations. Pulling back a split matching with two distinct
row parameters gives 330 distinct parameter triples.
-/

namespace WildExchange.Cyclic
open WildFour

abbrev Action := Fin 10 × Block × Layer

def row (g : Action) : Equiv.Perm Block where
  toFun i := g.1.succ*i + g.2.1
  invFun i := [1,6,4,3,9,2,8,7,5,10][g.1.val]?.getD 0 * (i-g.2.1)
  left_inv := by
    have undo : ∀ u : Fin 10, ∀ i : Block,
        [1,6,4,3,9,2,8,7,5,10][u.val]?.getD 0 * (u.succ*i) = i := by decide +kernel
    intro i
    dsimp only
    rw [add_sub_cancel_right,undo]
  right_inv := by
    have undo : ∀ u : Fin 10, ∀ i : Block,
        u.succ*([1,6,4,3,9,2,8,7,5,10][u.val]?.getD 0 * i) = i := by decide +kernel
    intro i
    dsimp only
    rw [undo,sub_add_cancel]

def layer (g : Action) : Equiv.Perm Layer where
  toFun j := j+g.2.2
  invFun j := j-g.2.2
  left_inv i := add_sub_cancel_right i _
  right_inv i := sub_add_cancel i _

def relabel (g : Action) : Equiv.Perm Point :=
  Equiv.optionCongr ((row g).prodCongr (layer g))

theorem relabel_none (g) : relabel g none = none := rfl

theorem relabel_some (g) (i : Block) (j : Layer) :
    relabel g (some (i,j)) = some (row g i,layer g j) := rfl

def params (a b : Block) (z : Layer) (g : Action) :=
  ((row g).symm a,(row g).symm b,(layer g).symm z)

open Fin.CommRing in
private theorem difference (g : Action) (i j : Block) :
    row g i - row g j = g.1.succ*(i-j) := by
  change g.1.succ*i + g.2.1 - (g.1.succ*j + g.2.1) = _
  ring

theorem unique_params {a b : Block} (ne : a ≠ b) (z : Layer) :
    Function.Injective (params a b z) := by
  have unique : ∀ u v : Fin 10, ∀ i : Block, i ≠ 0 → u.succ*i = v.succ*i → u = v := by
    decide +kernel
  intro g k eq
  let i := (row g).symm a
  let j := (row g).symm b
  let t := (layer g).symm z
  obtain ⟨ea,eb,ez⟩ := show i = (row k).symm a ∧ j = (row k).symm b ∧
      t = (layer k).symm z from by simpa only [Prod.mk.injEq,params] using eq
  have hi : row g i = row k i := ((row g).apply_symm_apply a).trans
    ((row k).eq_symm_apply.mp ea).symm
  have hj : row g j = row k j := ((row g).apply_symm_apply b).trans
    ((row k).eq_symm_apply.mp eb).symm
  have hz : layer g t = layer k t := ((layer g).apply_symm_apply z).trans
    ((layer k).eq_symm_apply.mp ez).symm
  have eu : g.1 = k.1 := by
    refine unique _ _ (i-j) (sub_ne_zero.mpr ((row g).symm.injective.ne ne)) ?_
    rw [← difference g,← difference k,hi,hj]
  change g.1.succ*i + g.2.1 = k.1.succ*i + k.2.1 at hi
  change t + g.2.2 = t + k.2.2 at hz
  rw [eu] at hi
  exact Prod.ext eu (Prod.ext (add_left_cancel hi) (add_left_cancel hz))

open Fin.CommRing in
private theorem respects (g : Action) (h i : Block) :
    row g (reflect h i) = reflect (row g h) (row g i) := by
  change g.1.succ*(2*h-i)+g.2.1 = 2*(g.1.succ*h+g.2.1)-(g.1.succ*i+g.2.1)
  ring

open Fin.CommRing in
private theorem layers (g : Action) (t j : Layer) :
    layer g (2*t-j) = 2*layer g t - layer g j := by
  change 2*t-j+g.2.2 = 2*(t+g.2.2)-(j+g.2.2)
  ring

theorem regular_pull {m : Point → Point} {h} (shape : regular m h) (g : Action) :
    regular (fun v => (relabel g).symm (m (relabel g v))) ((row g).symm h) := by
  intro i ne j
  obtain ⟨t,ht⟩ := shape (row g i) (mt (row g).eq_symm_apply.mpr ne) (layer g j)
  refine ⟨(layer g).symm t, (relabel g).symm_apply_eq.mpr ?_⟩
  rw [relabel_some,ht,relabel_some,respects,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- Use reflection about a in the layer of the missing vertex and
reflection about b between the other two layers. -/
def splitMate (a b : Block) (z : Layer) : Point → Point
  | none => some (a,z)
  | some (i,j) =>
    if j = z ∧ i = a then none
    else some (reflect (if j = z then a else b) i, 2*z-j)

private theorem transport (g : Action) (a b : Block) (z : Layer) (v : Point) :
    splitMate (row g a) (row g b) (layer g z) (relabel g v) =
      relabel g (splitMate a b z v) := by
  rcases v with _ | ⟨i,j⟩
  · rfl
  rw [relabel_some]
  simp only [splitMate,Equiv.apply_eq_iff_eq]
  split_ifs <;> simp only [relabel_none,relabel_some,respects,layers]

theorem split_pull (g : Action) (a b : Block) (z : Layer) :
    (fun v => (relabel g).symm (splitMate a b z (relabel g v))) =
      splitMate ((row g).symm a) ((row g).symm b) ((layer g).symm z) := by
  funext v
  apply (relabel g).symm_apply_eq.mpr
  simpa only [Equiv.apply_symm_apply] using
    transport g ((row g).symm a) ((row g).symm b) ((layer g).symm z) v

def allowed (m : Point → Point) : Prop :=
  (∃ h, regular m h) ∨ ∃ a b z, a ≠ b ∧ m = splitMate a b z

end WildExchange.Cyclic
