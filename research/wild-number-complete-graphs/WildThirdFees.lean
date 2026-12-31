import WildThirdExcess
import WildThirdRegular

/-! # Prices for the regular colours, with three or six exceptions -/

namespace WildExchange.Teams.Third
open Finset

/-- Common first seed, split seeds, or five special colours at one
home and one at a second home. -/
inductive Mode
  | joint
  | split
  | five

def old : Mode → ℕ | .five => 27 | _ => 30
def exceptions : Mode → ℕ | .five => 6 | _ => 3
def divided : Mode → Bool | .split => true | _ => false

abbrev Old (b : Mode) := Fin (old b) → Pattern
abbrev New (b : Mode) := Fin (exceptions b) → Record

def roots (p : Record) := if p.root = 0 then 0 else 1

/-- The twenty-one edges on the six marks and the root are all accounted for. -/
structure Marks {b : Mode} (R : Old b) (E : New b) : Prop where
  toRoot : (∑ i, (R i).roots) + (∑ j, roots (E j)) = 6
  inner : (∑ i, (R i).inner) + (∑ j, (E j).within) = 3
  same : (∑ i, (R i).same) + (∑ j, (E j).same) = 6
  diff : (∑ i, (R i).diff) + (∑ j, (E j).diff) = 6

def surcharge {b : Mode} (R : Old b) :=
  19976 * (∑ c, (R c).both) + 20810 * (∑ c, (R c).mixed) +
    6100 * (∑ c, (R c).rootCross)

private theorem rebate (p : Record) :
    unitCost * p.cost + (64000 + (12132*roots p + 4951*p.within + 4117*p.diff))*fillings ≤
      p.adjusted + 21252*p.same*fillings := by
  unfold Record.adjusted Record.discount Record.premium roots
  rw [Nat.mul_comm p.cost]
  split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

def credit : Mode → ℕ | .joint => 10743 | .split => 13036 | .five => 9294
def base (m : Mode) := old m * 23408 + 6*21252 - (6*4117 + 6*12132 + 3*4951 + credit m)

structure Saved (m : Mode) (R : Old m) : Prop where
  root : (∑ i, (R i).roots) ≤ if divided m then 3 else 4
  diff : (∑ i, (R i).diff) ≤ if divided m then 4 else 6
  same : (if divided m then 4 else 3) ≤ ∑ i, (R i).same

/-- Remove the offsets after applying the lower credit. -/
theorem balance {m : Mode} {R : Old m} {E : New m} (h : Marks R E) (d : Saved m R) :
    unitCost * ((∑ i, exactCost (R i)) + ∑ j, (E j).cost) ≤
      (base m - exceptions m * 64000 + surcharge R)*fillings + ∑ j, (E j).adjusted := by
  have a := sum_le_sum (s := univ) fun i _ => improved (R i)
  have b := sum_le_sum (s := univ) fun j _ => rebate (E j)
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at a
  rw [sum_add_distrib,← mul_sum,← sum_mul] at b
  conv_rhs at b => rw [sum_add_distrib,← sum_mul]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at a b
  obtain ⟨w,x,y,z⟩ := h
  obtain ⟨u,v,k⟩ := d
  unfold surcharge
  have f : fillings = 47784725839872000 := by decide
  rw [Nat.mul_add]
  rw [f] at a b ⊢
  cases m <;> simp only [base,credit,old,exceptions,divided, Bool.false_eq_true,ite_false,
    ite_true] at u v k a b w x y z ⊢ <;> omega

def minimum : Mode → ℕ | .split => 670 | _ => 669
def cap : Mode → ℕ | .joint => 233482 | .split => 249302 | .five => 304488
def extraCost : Mode → ℕ | .split => 18586800 | _ => 31791600
def margin : Mode → ℕ | .joint => 8252064 | .split => 12453630 | .five => 6759525
def choices : Mode → ℕ | .joint => 5 | .split => 3 | .five => 20
def winsBound : Mode → ℕ | .five => 58000000000000 | _ => 16000000000000

variable {S : Type*} (G : Finset S)

structure Surcharges (m : Mode) (R : S → Old m) : Prop where
  both : ∑ s ∈ G, ∑ c, (R s c).both ≤ if divided m then 300 else 600
  mixed : ∑ s ∈ G, ∑ c, (R s c).mixed ≤ if divided m then 400 else 600
  rootCross : ∑ s ∈ G, ∑ c, (R s c).rootCross ≤ if divided m then 700 else 1200

variable {G} {m : Mode} {R : S → Old m} {E : S → New m}

theorem surcharge_le (h : Surcharges G m R) :
    ∑ s ∈ G, surcharge (R s) ≤ extraCost m := by
  obtain ⟨a,b,c⟩ := h
  simp only [surcharge,sum_add_distrib,← mul_sum]
  cases m <;> simp [extraCost,divided] at a b c ⊢ <;> omega

def expense (A : Old m) (B : New m) := (∑ i, exactCost (A i)) + ∑ j, (B j).cost

theorem total_charge (marks : ∀ s ∈ G, Marks (R s) (E s)) (h : Surcharges G m R)
    (c : ∀ s ∈ G, Saved m (R s)) (amount : ℕ)
    (l : Fin (exceptions m) → List (ℕ × Record))
    (d : ∀ j, Assigned G (l j) fun s => E s j)
    (n : minimum m ≤ G.card)
    (upper : ∑ j, bound (minimum m) (prices (l j)) ≤ amount) :
    unitCost * (∑ s ∈ G, expense (R s) (E s)) ≤
      (G.card * (base m + amount) + extraCost m) * fillings := by
  have b := sum_le_sum fun s hs => balance (marks s hs) (c s hs)
  have e := sum_le_sum (s := univ) fun j _ =>
    assigned_bound (d j) (by cases m <;> decide) n
  rw [sum_add_distrib,← mul_sum,← sum_mul] at b
  conv_rhs at b => rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
  rw [sum_comm,← mul_sum,← sum_mul,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul] at e
  refine b.trans ((Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (surcharge_le h) _)) e).trans ?_)
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left G.card
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right upper _))) _).trans ?_
  exact le_of_eq (by cases m <;> simp [base,credit,old,exceptions] <;> ring)

end WildExchange.Teams.Third
