import WildFourthPair
import WildTeamsOrbits
import Mathlib.Algebra.BigOperators.Fin

/-!
# A common accounting argument for the four exceptional colours

A marking contributes once to every colour. A placement with
multiplicity m in the list can be used up to m times. The same set
of markings must be used in the bounds for every colour.
-/

namespace WildExchange.Teams.Fourth
open Finset Cyclic WildFour

variable {S C : Type*} [Fintype C]

structure Distribution (G : Finset S) (l : Prices) (p : S → ℕ) where
  index : S → Fin l.length
  value : ∀ s ∈ G, p s = (l.get (index s)).2
  count : ∀ i, (G.filter fun s => index s = i).card ≤ (l.get i).1

private theorem excess_eq (l : Prices) (z : ℕ) :
    Third.over z l = ∑ i : Fin l.length, (l.get i).1 * ((l.get i).2 - z) := by
  let f := fun a : ℕ × ℕ => a.1 * (a.2-z)
  have h : Third.over z l = (l.map f).sum := rfl
  rw [h,← Fin.sum_ofFn]
  have eq : List.ofFn (fun i => f (l.get i)) = l.map f := by
    change List.ofFn (f ∘ l.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  exact congrArg List.sum eq.symm

theorem below {G : Finset S} {l : Prices} {p : S → ℕ} (a : Distribution G l p) (z : ℕ) :
    ∑ s ∈ G, p s ≤ excess l G.card z := by
  have cap : ∑ s ∈ G, (p s - z) ≤ Third.over z l := by
    rw [excess_eq,← sum_fiberwise G a.index]
    apply sum_le_sum
    intro i hi
    have hv : ∀ s ∈ G.filter (fun t => a.index t = i), p s - z = (l.get i).2 - z := by
      intro s hs
      obtain ⟨h,k⟩ := mem_filter.mp hs
      rw [a.value s h,k]
    rw [sum_congr rfl hv,sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (a.count i)
  have h := sum_le_sum (s := G) (fun s _ => show p s ≤ z + (p s-z) by omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  exact h.trans (Nat.add_le_add_left cap _)

theorem ranked {G : Finset S} {l : Prices} {p : S → ℕ} (a : Distribution G l p)
    (positive : 0 < G.card) :
    ∑ s ∈ G, p s ≤ G.card * (upper l G.card + shift) := by
  let g := G.card
  let x := excess l g (Third.level g l)
  let k := (x+(g-1))/g
  have pos : 0 < g := positive
  have h : x + (g-1) < (k+1)*g :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at h
  have grow : k ≤ upper l g + shift := by change k ≤ k-shift+shift; omega
  refine (below a (Third.level g l)).trans ?_
  rw [Nat.mul_comm]
  exact le_trans (show x ≤ k*g by omega) (Nat.mul_le_mul_right _ grow)

variable (F : Factorization Point C) (G : Finset S) (L : S → Finset Line)
    (keyOf : (Point → Point → Prop) → S)

abbrev Colour := Fin 33

/-- The charge is the common translation minus the fees paid by a colour.
Only the charge sum is fixed. The assignment of edges to colours can
change at each point of G. -/
structure Filling (debit : ℕ) (p : Colour → S → ℕ) where
  which : Colour → C
  covers : Function.Surjective which
  charge : Colour → S → ℕ
  fees : ∀ s ∈ G, debit + (∑ i, charge i s) = 33 * shift
  cost : ∀ i, ∀ s ∈ G, unitCost * (Teams.loss F (L s) (which i)).card +
    charge i s * fillings ≤ p i s * fillings
  size : ∀ s ∈ G, (L s).card = fillings
  team : Point → ℕ
  mark : Point
  ordered : ∀ s ∈ G, ∀ P ∈ L s, Ordered team mark P
  read : ∀ s ∈ G, ∀ P ∈ L s, keyOf (together P) = s

variable {F G L keyOf} {debit : ℕ} {p : Colour → S → ℕ}

def Bill (margin g debit total : ℕ) :=
  margin + g*debit + total ≤ g * (unitCost + 33*shift)

private theorem pointwise (a : Filling F G L keyOf debit p) (s : S) (hs : s ∈ G) :
    (unitCost + 33*shift) * fillings ≤ unitCost * (wins F (L s)).card +
      debit * fillings + (∑ i, p i s) * fillings := by
  classical
  let T := fun i => Teams.loss F (L s) (a.which i)
  have incl : L s ⊆ wins F (L s) ∪ univ.biUnion T := by
    intro P h
    by_cases ok : bad F P = ∅
    · exact mem_union_left _ ((mem_wins F _ _).mpr ⟨h,ok⟩)
    obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr ok
    obtain ⟨i,rfl⟩ := a.covers c
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h,hc⟩⟩)
  have cov : fillings ≤ (wins F (L s)).card + ∑ i, (T i).card := by
    rw [← a.size s hs]
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h := sum_le_sum (s := univ) fun i _ => a.cost i s hs
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul] at h
  have m := Nat.mul_le_mul_left unitCost cov
  rw [Nat.mul_add] at m
  rw [Nat.add_mul,← a.fees s hs,Nat.add_mul]
  unfold T at m
  omega

theorem amount {margin : ℕ} (a : Filling F G L keyOf debit p)
    (cap : Bill margin G.card debit (∑ i, ∑ s ∈ G, p i s)) :
    margin * fillings ≤ unitCost * (∑ s ∈ G, (wins F (L s)).card) := by
  have h := sum_le_sum (pointwise a)
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_const,Nat.nsmul_eq_mul,← sum_mul,sum_comm] at h
  have w := Nat.mul_le_mul_right fillings cap
  simp only [Nat.mul_assoc,Nat.add_mul] at w h
  omega

end WildExchange.Teams.Fourth
