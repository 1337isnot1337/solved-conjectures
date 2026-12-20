import Conjectures.ErdosFaudreeOrdmanFiveHighData
import Conjectures.ErdosFaudreeOrdmanFiveReward
import Conjectures.ErdosFaudreeOrdmanFiveTree

/-! Integer leaf tests at the upper endpoint of the high-pair
comparison. A leaf supplies two upper bounds on square roots, two
lower bounds on slack and a lower bound on their geometric mean. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
open Grid

structure Side where
  ratio : ℕ
  z : ℕ

structure Witness where
  l : Side
  r : Side
  root : ℕ

def smallNum (k : Kind) (lo hi other_lo : ℕ) :=
  up (reward k hi * reward k hi) (Q+min lo ((lo+other_lo)/2))

def bigNum (k : Kind) (hi _other_lo ratio : ℕ) := up (reward k hi * ratio) Q

def Side.ok (k : Kind) (lo hi other_lo : ℕ) (w : Side) : Bool :=
  let B := bigNum k hi other_lo w.ratio
  let m := (Q+lo)/2-Q/3
  decide ((Q+hi)*Q^2 ≤ w.ratio^2*(Q+min hi ((hi+other_lo)/2)) ∧
    (w.z = 0 ∨ (w.z+B ≤ Q+lo ∧ 2*w.z ≤ 3*(reward k lo-1)) ∨
      (reward k hi ≤ m ∧ (w.z+B)^2 ≤ (Q+lo)*m)))

def accept (a b : Kind) (cost error : ℕ) (w : Witness) (s t u v : ℕ) : Bool :=
  let l := smallNum a s t u
  let r := smallNum b u v s
  let p := bigNum a t u w.l.ratio
  let q := bigNum b v s w.r.ratio
  let paid := cost*(s+u)/2000
  decide (w.l.ok a s t u = true ∧ w.r.ok b u v s = true ∧ w.root^2 ≤ w.l.z*w.r.z ∧
    l*r ≤ paid^2 ∧ p*r ≤ paid^2 ∧ l*q ≤ paid^2 ∧
    p*q ≤ (paid+error*w.root/1000)^2)

def Covered (a b : Kind) (cost error : ℕ) : Prop :=
  ∃ tree : Grid.Tree Witness, tree.check (accept a b cost error) 6000000 Q 6000000 Q = true

end ErdosFaudreeOrdmanRectangle.Five.High
