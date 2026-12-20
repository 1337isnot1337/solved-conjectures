import Conjectures.CliqueFreePackingCopies

/-!
# Triangle retention from aggregate label costs

A missing triangle has either a failed qualification or a pair
of disagreeing labels at one of its corners. Sum over all six
orders to charge these losses to the chosen labels.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} {G : SimpleGraph V} {q : V → ℝ}
    {Y : V → V → V} {Q : V → V → V → Prop} {i j k : V}

def reject (Q : V → V → V → Prop) (i j u : V) : ℝ := if Q i j u then 0 else 1

def risk (G : SimpleGraph V) (q : V → ℝ) (Y : V → V → V) (Q : V → V → V → Prop)
    (i j k : V) := term G q i j k * reject Q i j (Y i j) +
      Coupling.gap (term G q i j k) (Y i j) (Y i k)

theorem risk_nonneg (hq : ∀ i, 0 < q i) (G : SimpleGraph V)
    (Y : V → V → V) (Q : V → V → V → Prop) (i j k : V) : 0 ≤ risk G q Y Q i j k := by
  have ht := term_nonneg hq G i j k
  unfold risk reject Coupling.gap
  split_ifs <;> positivity

private theorem safe (hq : ∀ i, 0 < q i)
    (small : risk G q Y Q i j k < term G q i j k) :
    Q i j (Y i j) ∧ Y i j = Y i k := by
  have ht := term_nonneg hq G i j k
  unfold risk reject Coupling.gap at small
  split_ifs at small <;> first | exact ⟨by assumption,by assumption⟩ | linarith

theorem triangle_price (hq : ∀ i, 0 < q i) (G : SimpleGraph V)
    (Y : V → V → V) (Q : V → V → V → Prop) (i j k : V) :
    term G q i j k ≤ lifted G q Y Q i j k + six (risk G q Y Q) i j k := by
  have a := risk_nonneg hq G Y Q i j k
  have b := risk_nonneg hq G Y Q i k j
  have c := risk_nonneg hq G Y Q j i k
  have d := risk_nonneg hq G Y Q j k i
  have e := risk_nonneg hq G Y Q k i j
  have f := risk_nonneg hq G Y Q k j i
  have g := lifted_nonneg hq G Y Q i j k
  unfold six
  by_contra! short
  have tri : Tri G i j k := by
    by_contra no
    have z : term G q i j k = 0 := ite_eq_right no
    linarith only [a,b,c,d,e,f,g,short,z]
  have h₁ := term_flip G q i j k
  have h₂ := term_swap G q i j k
  have h₃ := h₂.trans (term_flip G q j i k)
  have h₄ := h₁.trans (term_swap G q i k j)
  have h₅ := h₄.trans (term_flip G q k i j)
  have paid (i' j' k' : V) (s : risk G q Y Q i' j' k' < term G q i' j' k') := safe hq s
  obtain ⟨qa,ia⟩ := paid i j k (by linarith only [b,c,d,e,f,g,short])
  obtain ⟨qb,_⟩ := paid i k j (by linarith only [a,c,d,e,f,g,short,h₁])
  obtain ⟨qc,jc⟩ := paid j i k (by linarith only [a,b,d,e,f,g,short,h₂])
  obtain ⟨qd,_⟩ := paid j k i (by linarith only [a,b,c,e,f,g,short,h₃])
  obtain ⟨qe,ke⟩ := paid k i j (by linarith only [a,b,c,d,f,g,short,h₄])
  obtain ⟨qf,_⟩ := paid k j i (by linarith only [a,b,c,d,e,g,short,h₅])
  rw [← ia] at qb
  rw [jc] at qc
  rw [← ke] at qf
  have copy : Tri (copies G Y Q) (i,Y i j) (j,Y j k) (k,Y k i) :=
    ⟨⟨tri.1,rfl,jc.symm,qa,qc⟩,⟨tri.2.1,ia,rfl,qb,qe⟩,⟨tri.2.2,rfl,ke,qd,qf⟩⟩
  have eq : lifted G q Y Q i j k = term G q i j k := by
    rw [lifted,term,ite_eq_left copy,term,ite_eq_left tri]
    rfl
  linarith only [a,b,c,d,e,f,short,eq]

variable [Fintype V]

def arcMass (G : SimpleGraph V) (q : V → ℝ) (i j : V) := ∑ k, term G q i j k

def unary (G : SimpleGraph V) (q : V → ℝ) (Q : V → V → V → Prop) (i j u : V) :=
  arcMass G q i j*reject Q i j u

theorem retention (hq : ∀ i, 0 < q i) (G : SimpleGraph V)
    (Y : V → V → V) (Q : V → V → V → Prop) :
    triangleTotal G q ≤ triangleTotal (copies G Y Q) (q ∘ Prod.fst) +
      6*∑ i, Coupling.bill univ (unary G q Q i) (term G q i) (Y i) := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => triangle_price hq G Y Q i j k
  simp only [sum_add_distrib,six_sum] at h
  have eq (i : V) : (∑ j, ∑ k, risk G q Y Q i j k) =
      Coupling.bill univ (unary G q Q i) (term G q i) (Y i) := by
    simp only [risk,Coupling.bill,unary,arcMass,sum_mul,sum_add_distrib]
  simp only [eq] at h
  exact h.trans (add_le_add_left (lifted_sum hq G Y Q) _)

end Dual

end
end CliqueFreePacking.Drift
