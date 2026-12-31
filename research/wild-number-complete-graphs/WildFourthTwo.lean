import WildFourthCaps
import WildFourthMass

/-! # The two-team case, combined -/

namespace WildExchange.Teams.Fourth
open Finset WildFour Cyclic

structure PairPlan where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  sum : a.val + b.val = c.val + d.val
  state : Fin 4 → Fin 4
  shared : Bool

namespace PairPlan

def big (p : PairPlan) := decide (4 ≤ p.a.val + p.b.val)

def regular (s : Bool) (i : Fin 29) : ℕ :=
  if i.val < 9 then 0 else if i.val < 20 then 48
  else if i.val < 28 || !s then 26 else 27

private def append (x : ℕ) {n : ℕ} (f : Fin n → ℕ) : Fin (n+1) → ℕ :=
  Fin.cons x f

def task (p : PairPlan) : Colour → ℕ :=
  append (4*(p.a.val+1) + (p.state 0).val)
    (append (4*(p.b.val+1) + (p.state 1).val)
      (append (4*(p.c.val+7) + (p.state 2).val)
        (append (4*(p.d.val+7) + (p.state 3).val) (regular p.shared))))

def Usable (p : PairPlan) := ∀ i, p.task i ∈ jobs

private theorem small : ∀ x : Fin 5, ∀ t : Fin 4, ∀ z : Bool,
    cap z (4*(x.val+1)+t.val) = first z (x.val+1) ∧
    cap z (4*(x.val+7)+t.val) = second z (x.val+1) := by decide +kernel

private theorem old : ∀ s z : Bool,
    45106 + (∑ i : Fin 29, cap z (regular s i)) ≤ (if z then 745581 else 751278) := by
  intro s z
  cases s <;> cases z <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem sums : ∀ a b c d : Fin 5, a.val + b.val = c.val + d.val →
    let z := decide (4 ≤ a.val + b.val)
    (if z then 745581 else 751278) +
      first z (a.val+1) + first z (b.val+1) + second z (c.val+1) + second z (d.val+1)
      ≤ 995751 := by decide +kernel

theorem together (p : PairPlan) : 45106 + (∑ i, cap p.big (p.task i)) ≤ 995751 := by
  have h := sums p.a p.b p.c p.d p.sum
  change (if p.big then 745581 else 751278) + first p.big (p.a.val+1) +
    first p.big (p.b.val+1) + second p.big (p.c.val+1) + second p.big (p.d.val+1) ≤ 995751 at h
  have v := old p.shared p.big
  unfold task append
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [(small _ _ _).1,(small _ _ _).1,(small _ _ _).2,(small _ _ _).2]
  omega

theorem cost (p : PairPlan) (v : p.Usable) (i : Colour) (z : Bool) :
    upper (fees (p.task i)) (count z) ≤ cap z (p.task i) := by
  have h : ∀ k ∈ jobs, k < 49 := by decide +kernel
  exact single ⟨p.task i,h _ (v i)⟩ (v i) z

end PairPlan

variable {S : Type*} {G : Finset S} {score : Colour → S → ℕ}

theorem two_bill (p : PairPlan) (v : p.Usable) (n : G.card = count p.big)
    (a : ∀ i, Distribution G (fees (p.task i)) (score i)) :
    Bill 23926119 G.card 45106 (∑ i, ∑ s ∈ G, score i s) := by
  have pos : 0 < G.card := by rw [n]; unfold count; split <;> decide
  have capPay : (∑ i, ∑ s ∈ G, score i s) ≤ G.card * ((∑ i, cap p.big (p.task i)) + 33*shift) := by
    have t (i) : (∑ s ∈ G, score i s) ≤ G.card * (cap p.big (p.task i) + shift) := by
      refine (ranked (a i) pos).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
      rw [n]
      exact p.cost v i _
    have h := sum_le_sum (s := univ) fun i _ => t i
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
    exact h
  have k := p.together
  unfold Bill
  rw [n] at capPay ⊢
  cases e : p.big <;> rw [e] at k capPay <;>
    simp only [count,unitCost,shift,reduceCtorEq,↓reduceIte] at capPay ⊢ <;> omega

end WildExchange.Teams.Fourth
