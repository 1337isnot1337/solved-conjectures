import WildTeamsExcess
import WildExchangeScore

/-!
# Adding the marked edge prices

In each good pair of seeds we know the four counts below by looking at
the complete graph on the marks. Their purpose here is to eliminate
all individual edge prices, leaving only the extra charges for pairs
of edges in the same regular colour.
-/

namespace WildExchange.Teams
open Finset

/-- The regular marked pattern, recorded relative to its home. -/
structure Pattern where
  h : Fin 4
  m : Fin 7
  ok : good h.val m.val = true

def Pattern.roots (a : Pattern) := if a.h.val = 1 ∨ a.h.val = 2 then 1 else 0
def Pattern.inner (a : Pattern) := if a.h.val = 3 then 1 else 0
def Pattern.same (a : Pattern) :=
  if a.m.val = 1 ∨ a.m.val = 2 then 1 else if a.m.val = 5 then 2 else 0
def Pattern.diff (a : Pattern) :=
  if a.m.val = 3 ∨ a.m.val = 4 then 1 else if a.m.val = 6 then 2 else 0

/-- Pairs of ordinary cross edges, a home pair and a cross edge,
and a root edge and a cross edge, respectively. -/
def Pattern.both (a : Pattern) := if 5 ≤ a.m.val then 1 else 0
def Pattern.mixed (a : Pattern) :=
  if a.h.val = 3 ∧ (a.m.val = 3 ∨ a.m.val = 4) then 1 else 0
def Pattern.rootCross (a : Pattern) := a.roots * (a.same + a.diff)
def Pattern.cost (a : Pattern) := regular a.h.val a.m.val

def Marking.inner (p : Marking) := if p.d = 0 then 1 else 0
def Marking.same (p : Marking) := if p.f = 1 ∨ p.f = 2 then 1 else 0
def Marking.diff (p : Marking) := (if p.b = 0 then 1 else 0) +
    (if p.d = 1 then 1 else 0) + (if p.f = 0 then 1 else 0)

abbrev Family := Fin 31 → Pattern

structure Balanced (R : Family) (p q : Marking) : Prop where
  roots : (∑ c, (R c).roots) = 4
  inner : (∑ c, (R c).inner) + p.inner + q.inner = 3
  same : (∑ c, (R c).same) + p.same + q.same = 6
  diff : (∑ c, (R c).diff) + p.diff + q.diff = 6

def charges (R : Family) :=
  19976 * (∑ c, (R c).both) + 20810 * (∑ c, (R c).mixed) +
    6100 * (∑ c, (R c).rootCross)

private theorem price (a : Pattern) :
    unitCost * a.cost + (12132*a.roots + 4951*a.inner + 4117*a.diff)*fillings ≤
      (23408 + 21252*a.same + 19976*a.both + 20810*a.mixed + 6100*a.rootCross)*fillings := by
  obtain ⟨h,m,ok⟩ := a
  revert ok
  revert h m
  decide +kernel

private theorem rate (p : Marking) :
    p.allowance + 4951*p.inner + 4117*p.diff = 50000 + 21252*p.same := by
  unfold Marking.allowance Marking.inner Marking.diff Marking.same
  unfold yes
  have low : (if p.b = 0 then 1 else 0)+(if p.d = 1 then 1 else 0)+
      (if p.f = 0 then 1 else 0) ≤ 3 := by split_ifs <;> decide
  have one : (if p.d = 0 then 1 else 0) ≤ 1 := by split <;> decide
  omega

private theorem cancel {u l z d m t : ℕ}
    (step : u + l*m ≤ z*m) (price : z+d = t+l) : u+d*m ≤ t*m := by
  have h := Nat.add_le_add_right step (d*m)
  rw [← Nat.add_mul,price,Nat.add_mul] at h
  omega

theorem balance {R : Family} {p q : Marking} (ok : Balanced R p q) :
    unitCost * (∑ c, (R c).cost) + (p.allowance+q.allowance)*fillings ≤
      (865077 + charges R)*fillings := by
  have total := sum_le_sum (s := univ) fun c _ => price (R c)
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at total
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have a := rate p
  have b := rate q
  obtain ⟨w,x,y,z⟩ := ok
  let l := 12132 * (∑ c, (R c).roots) + 4951 * (∑ c, (R c).inner) + 4117 * (∑ c, (R c).diff)
  have e : 31 * 23408 + 21252 * (∑ c, (R c).same) +
      19976 * (∑ c, (R c).both) + 20810 * (∑ c, (R c).mixed) +
      6100 * (∑ c, (R c).rootCross) + (p.allowance+q.allowance) = 865077 + charges R + l := by
    unfold charges l
    omega
  exact cancel total e

structure Rare {S : Type*} (G : Finset S) (R : S → Family) : Prop where
  both : ∑ s ∈ G, ∑ c, (R s c).both ≤ 600
  mixed : ∑ s ∈ G, ∑ c, (R s c).mixed ≤ 600
  rootCross : ∑ s ∈ G, ∑ c, (R s c).rootCross ≤ 1200

theorem charges_le {S : Type*} {G : Finset S} {R : S → Family} (r : Rare G R) :
    ∑ s ∈ G, charges (R s) ≤ 31791600 := by
  obtain ⟨a,b,c⟩ := r
  simp only [charges,sum_add_distrib,← mul_sum]
  omega
end WildExchange.Teams
