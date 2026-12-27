import StarFourTransferCosts
import StarFourSystem
import StarFourTailStructure
import SuffixSmallerBounds

/-!
# Four remaining positions and arbitrary gaps

The two suffix terms always have polynomial lower constructions.
For gaps two and three the previous smaller-set bound matches their
maximum. Only gap one can need an extra term.
-/

namespace Stars.FourTail
open Finset

def suffixes (r n a b : ℕ) (d : ℕ → ℕ) : ℕ :=
  max (n^a * (d a * d b)^4) (n^b * d b^(r-b))

def grouped (r n a b : ℕ) (d : ℕ → ℕ) : ℕ :=
  n^(r-3) * (d a * d b) * (min (d a) (d b))^2

def formula (r n a b : ℕ) (d : ℕ → ℕ) : ℕ :=
  if b = a+1 ∧ r ≤ 9 then max (suffixes r n a b d) (grouped r n a b d)
  else suffixes r n a b d

variable {r n a b : ℕ} {d : ℕ → ℕ}

theorem two_products (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i) :
    blockProduct d a r = d a * d b ∧ blockProduct d b r = d b := by
  have hb := (active b).mp (by simp)
  have last : blockProduct d b r = d b := by
    refine prod_eq_single b ?_ (fun h => (h (mem_Ico.mpr ⟨le_rfl, hb.2.1⟩)).elim)
    intro i hi ne
    obtain ⟨bi,ir⟩ := mem_Ico.mp hi
    have positive := pos i (mem_Ico.mpr ⟨hb.1.trans bi, ir⟩)
    by_contra other
    have split := (active i).mpr ⟨by omega,ir,by omega⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at split
    omega
  exact ⟨(adjacent_product pos (by simp [ab]) active (List.infix_refl _)).trans
    (congrArg (d a * ·) last), last⟩

/-- The precise part of the structural theorem needed by the support count. -/
def Classification (r : ℕ) : Prop :=
  ∀ F G : Finset (Fin r) → Prop, System F G →
    r ≤ 9 ∧ (∀ x, ¬ F {x}) ∧ ∃ x y z, Transversal F G x y z

theorem classification (large : 8 ≤ r) : Classification r := by
  intro F G h
  simpa only [Fintype.card_fin] using structure_theorem h (by simpa using large)

/-- Transfer the structural conclusion to a cardinality bound. -/
theorem adjacent_of_classification (cover : Classification r) (tail : a+4 = r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    {R : Finset (Fin r → Fin n)} (obs : Obstructing R d) :
    R.card ≤ formula r n a (a+1) d := by
  rcases le_or_gt R.card (suffixes r n a (a+1) d) with small | large
  · unfold formula
    split
    · exact le_max_of_le_left small
    exact small
  rw [suffixes, show r-(a+1) = 3 by omega] at large
  obtain ⟨hi,ns,x,y,z,tr⟩ := cover _ _ (rich_system tail pos active obs large)
  have cost : TripleCost R (d a) (d (a+1)) :=
    fun ht ct out => rich_cost tail pos active obs ht ct out
  have pa := Nat.zero_lt_of_lt ((active a).mp (by simp)).2.2
  have pb := Nat.zero_lt_of_lt ((active (a+1)).mp (by simp)).2.2
  rw [formula, ite_eq_left (by exact ⟨rfl,hi⟩ : a+1 = a+1 ∧ r ≤ 9)]
  exact le_max_of_le_right (tr.count cost ns pa pb)

/-- The upper bound on the relation maximum uses no restriction on
the product of the two active degrees in the adjacent case. -/
theorem adjacent_upper (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (active : ∀ k, k ∈ [a,a+1] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k) :
    relationMaximum r n d ≤ formula r n a (a+1) d := by
  classical
  apply Finset.sup_le
  intro R hR
  exact adjacent_of_classification (classification large) tail pos active
    (mem_filter.mp hR).2

/-- No auxiliary term is needed when the gap is at least two. -/
theorem gap_upper (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (gap : a+2 ≤ b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) : relationMaximum r n d ≤ suffixes r n a b d := by
  have ab : a < b := by omega
  have hb := (active b).mp (by simp)
  obtain ⟨first,last⟩ := two_products pos ab active
  have small : blockProduct d a r ≤ n := first.le.trans fit
  have upper := Smaller.two_volumes pos ab active small (by omega) (by
    rw [Smaller.rate, ite_eq_right (by omega : ¬ 3*(b-a)+2 ≤ r-a),
      min_eq_right (by omega : r-a-(b-a) ≤ b-a+1), show r-a-(b-a) = r-b by omega]
    exact min_le_right _ _)
  rwa [first,last, show r-a = 4 by omega] at upper

/-- Two active split levels with four coordinates remaining at the first. -/
theorem formula_upper (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) :
    relationMaximum r n d ≤ formula r n a b d := by
  by_cases h : b = a+1
  · subst b
    exact adjacent_upper large tail pos active
  rw [formula, ite_eq_right (fun e => h e.1 : ¬(b = a+1 ∧ r ≤ 9))]
  exact gap_upper large tail pos (by omega) active fit

end Stars.FourTail
