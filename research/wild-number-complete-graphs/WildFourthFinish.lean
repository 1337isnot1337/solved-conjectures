import WildFourthVerified
import WildFourthSeed
import WildFourthGrid
import WildFourthPrices
import WildFourthTwo
import WildFourthRepair

/-!
# From the data of the marked matchings to winning pairs of exchanges

The identification of the filling sets, component counts and individual
placement records for a graph is written. The 58,758,318-model check for
three teams is external. The two-team numerical check is internal.
-/

namespace WildExchange.Teams.Fourth
open Finset WildFour Cyclic

variable {C S : Type*} [Fintype C] (F : Factorization Point C) (G : Finset S)

/-- Data read from one choice of seeds, free markings and orientation.
The cost test uses the component recurrence and no table lookups. -/
structure Data where
  L : S → Finset Line
  which : Colour → C
  covers : Function.Surjective which
  keyOf : (Point → Point → Prop) → S
  owner : S → Ticket → Colour
  key : Colour → S → ℕ
  cost : ∀ i, ∀ s ∈ G, unitCost * (Teams.loss F (L s) (which i)).card ≤
    evaluate (key i s) * fillings
  size : ∀ s ∈ G, (L s).card = fillings
  team : Point → ℕ
  mark : Point
  ordered : ∀ s ∈ G, ∀ P ∈ L s, Ordered team mark P
  read : ∀ s ∈ G, ∀ P ∈ L s, keyOf (together P) = s

variable {F G}

def Data.score (a : Data F G) (t : Sheet) (i : Colour) (s : S) :=
  evaluate (a.key i s) + charge t (a.owner s) i

def Data.filling (a : Data F G) (t : Sheet) :
    Filling F G a.L a.keyOf (debit t) (a.score t) where
  which := a.which
  covers := a.covers
  charge := fun i s => charge t (a.owner s) i
  fees := fun s _ => balanced t (a.owner s)
  cost := by
    intro i s hs
    rw [Data.score,Nat.add_mul]
    exact Nat.add_le_add_right (a.cost i s hs) _
  size := a.size
  team := a.team
  mark := a.mark
  ordered := a.ordered
  read := a.read

def exactFees (p : ℕ) : Prices :=
  (paired p).map fun (n,b) =>
    (n,evaluate (b.code false) + shift + pairRefund b.links - pairFee b.links)

theorem price_list (p : ℕ) : fees p = exactFees p := by
  simp only [fees,exactFees,pairScore,fast_eq]

open Seeds in
theorem two_teams (nc : Fintype.card C = 33) (p : PairPlan) (v : p.Usable)
    (U V : Finset Pair) (D : Finset (Pair × Pair))
    (x : U.card ≤ 33-2*(p.c.val+1)) (y : V.card ≤ 33-2*(p.d.val+1))
    (h : Sparse V) (f : D.card ≤ 660)
    (data : ∀ G ⊆ pool U V \ D, G.card = count p.big →
      ∃ a : Data F G, ∀ i, Nonempty (Distribution G (exactFees (p.task i)) (a.score 0 i))) :
    Conclusion F 23926119 := by
  have size : count p.big ≤ 5231 + 200*(p.c.val+1+(p.d.val+1)) := by
    have e := p.sum
    simp only [count, PairPlan.big, decide_eq_true_eq]
    split <;> omega
  obtain ⟨H,hh,n⟩ := Seeds.choose U V D (by omega) (by omega) (by omega) (by omega)
    x y h f size
  obtain ⟨a,r⟩ := data H hh n
  refine repair (by decide) (a.filling 0) nc ?_
  rw [show debit 0 = 45106 by decide]
  refine two_bill p v n ?_
  intro i
  rw [price_list]
  exact (r i).some

/-- One grid per colour. Rows and columns can be interchanged. The sole
joint numerical test is on the grid bounds and the sum of the prices. -/
theorem three_teams (nc : Fintype.card C = 33) (a : Data F G) (t : Sheet)
    (u : ∀ i, Grid.Use G (a.score t i))
    (certificate : 120000 + G.card*debit t + (∑ i, Grid.bound (u i).table G.card) ≤
      G.card * (unitCost + 33*shift)) : Conclusion F 120000 := by
  apply repair (by decide) (a.filling t) nc
  exact le_trans (Nat.add_le_add_left (sum_le_sum fun i _ => Grid.at_most (u i)) _) certificate

end WildExchange.Teams.Fourth
