import Conjectures.ErdosFaudreeOrdmanColours
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-! Give each clique an integer multiplicity. Every missing occurrence
of an edge can be filled with a two-element clique. Orienting the base
pairs avoids paying twice. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [Fintype A] [LinearOrder V]

def count (K : A → Finset V) (m : A → ℕ) (i j : V) := ∑ a ∈ fibre K i j, m a

theorem count_eq (K : A → Finset V) (m : A → ℕ) (i j : V) :
    count K m i j = ∑ a, if i ∈ K a ∧ j ∈ K a then m a else 0 := by
  simp [count,← sum_filter,show fibre K i j = univ.filter (fun a => i ∈ K a ∧ j ∈ K a)
    from by ext; simp [mem_fibre]]

theorem expand (K : A → Finset V) (m : A → ℕ) (i j : V) :
    (fibre (fun a : Σ a, Fin (m a) => K a.1) i j).card = count K m i j := by
  let L := fun a : Σ a, Fin (m a) => K a.1
  have eq : (fibre L i j).card = count L (fun _ => 1) i j := by simp [count]
  rw [eq,count_eq,count_eq,Fintype.sum_sigma]
  unfold L
  apply sum_congr rfl
  intro a _
  by_cases h : i ∈ K a ∧ j ∈ K a <;> simp [h]

def pair (R : V → V → Prop) (e : V × V) : Finset V :=
  if e.1 < e.2 ∧ R e.1 e.2 then {e.1,e.2} else ∅

theorem pair_cases {R : V → V → Prop} {e : V × V} {i j : V} (ne : i ≠ j)
    (hi : i ∈ pair R e) (hj : j ∈ pair R e) :
    R e.1 e.2 ∧ e.1 < e.2 ∧ (e = (i,j) ∨ e = (j,i)) := by
  rcases e with ⟨u,v⟩
  by_cases h : u < v ∧ R u v
  · refine ⟨h.2,h.1,?_⟩
    simp [pair,h] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all
  simp [pair,h] at hi

variable [Fintype V]

theorem pair_count (R : V → V → Prop) (w : V × V → ℕ) {i j : V} (lt : i < j) (r : R i j) :
    count (pair R) w i j = w (i,j) := by
  have h : fibre (pair R) i j = {(i,j)} := by
    ext e
    rw [mem_fibre,mem_singleton]
    constructor
    · rintro ⟨hi,hj⟩
      obtain ⟨_,l,eq|eq⟩ := pair_cases lt.ne hi hj
      · exact eq
      subst e
      exact (lt.asymm l).elim
    rintro rfl
    simp [pair,lt,r]
  rw [count,h,sum_singleton]

theorem combined (R : V → V → Prop) (w : V × V → ℕ) (K : A → Finset V) (m : A → ℕ)
    (i j : V) :
    count (Sum.elim K (pair R)) (Sum.elim m w) i j = count K m i j + count (pair R) w i j := by
  simp only [count_eq,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

def missing (R : V → V → Prop) (K : A → Finset V) (m : A → ℕ) (p : ℕ) (e : V × V) : ℕ :=
  if e.1 < e.2 ∧ R e.1 e.2 then p - count K m e.1 e.2 else 0

theorem fill (R : V → V → Prop) (sym : ∀ i j, R i j → R j i)
    (K : A → Finset V) (m : A → ℕ) (p : ℕ)
    (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R i j)
    (cap : ∀ i j, i ≠ j → R i j → count K m i j ≤ p) :
    ∃ (B : Type) (_ : Fintype B) (L : B → Finset V),
      (∀ a, ∀ i ∈ L a, ∀ j ∈ L a, i ≠ j → R i j) ∧
      (∀ i j, i ≠ j → R i j → (fibre L i j).card = p) ∧
      Fintype.card B = (∑ a, m a) + ∑ e, missing R K m p e := by
  let w := missing R K m p
  let n := Sum.elim m w
  let H := Sum.elim K (pair R)
  let B := Σ a, Fin (n a)
  let L (b : B) := H b.1
  have line (i j : V) (lt : i < j) (r : R i j) : (fibre L i j).card = p := by
    rw [expand H n]
    unfold H n
    rw [combined,pair_count R w lt r]
    have h := cap i j lt.ne r
    simp only [w,missing,lt,r,and_self,ite_true]
    omega
  refine ⟨B,inferInstance,L,?_,?_,?_⟩
  · rintro ⟨a|e,t⟩ i hi j hj ne
    · exact valid a i hi j hj ne
    obtain ⟨h,_,eq|eq⟩ := pair_cases (R := R) (e := e) ne hi hj
    · subst e; exact h
    subst e
    exact sym _ _ h
  · intro i j ne r
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact line i j lt r
    rw [fibre_swap]
    exact line j i gt (sym _ _ r)
  · simp [B,Fintype.card_sigma,Fintype.sum_sum_type,n,w]

end
end ErdosFaudreeOrdmanRectangle.Lift
