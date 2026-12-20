import Conjectures.PCFHighSmall

/-! The auxiliary graph on the large-degree vertices, keeping all other
vertices isolated so we can use the original vertex and list types. -/

namespace PCF

open Finset

variable {V : Type} [DecidableEq V]

def high [Fintype V] (N : V → Finset V) (Δ : ℕ) :=
  univ.filter fun v => Δ < 4*(N v).card

def front (N : V → Finset V) (X : Finset V) (v : V) := N v ∩ X

def exceptions (N : V → Finset V) (X : Finset V) (L : ℕ) :=
  X.filter fun v => (front N X v).card < L

def middle [Fintype V] (N : V → Finset V) (X : Finset V) (h L : ℕ) :=
  univ.filter fun v => v ∉ X ∧ h+2 ≤ (front N X v).card ∧ (front N X v).card < L

def largeSets [Fintype V] (N : V → Finset V) (X : Finset V) (L : ℕ) :=
  univ.filter fun v => L ≤ (front N X v).card

def targets (N : V → Finset V) (X : Finset V) (h : ℕ) (x v : V) :=
  if v ∈ X then {v}
  else if (front N X v).card ≤ h+1 then (front N X v).erase x else ∅

def aux (N : V → Finset V) (X : Finset V) (h : ℕ) (x : V) :=
  if x ∈ X then (N x).biUnion (targets N X h x) else ∅

variable {N : V → Finset V} {X : Finset V} {h : ℕ} {x y v : V}

theorem aux_original (hx : x ∈ X) (hy : y ∈ X) (adj : y ∈ N x) :
    y ∈ aux N X h x := by
  rw [aux,ite_eq_left hx]
  exact mem_biUnion.mpr ⟨y,adj,by simp [targets,hy]⟩

theorem aux_clique (sn : Simple N) (hv : v ∉ X) (tiny : (front N X v).card ≤ h+1)
    (hx : x ∈ front N X v) (hy : y ∈ front N X v) (ne : y ≠ x) : y ∈ aux N X h x := by
  obtain ⟨xn,xx⟩ := mem_inter.mp hx
  rw [aux,ite_eq_left xx]
  exact mem_biUnion.mpr ⟨v,sn.symm xn,by
    rw [targets,ite_eq_right hv,ite_eq_left tiny]
    exact mem_erase.mpr ⟨ne,hy⟩⟩

theorem aux_simple (sn : Simple N) (X : Finset V) (h : ℕ) : Simple (aux N X h) := by
  constructor
  · intro x y adj
    by_cases hx : x ∈ X
    · rw [aux,ite_eq_left hx] at adj
      obtain ⟨v,hv,hy⟩ := mem_biUnion.mp adj
      by_cases H : v ∈ X
      · rw [targets,ite_eq_left H,mem_singleton] at hy
        subst v
        exact aux_original H hx (sn.symm hv)
      rw [targets,ite_eq_right H] at hy
      split at hy
      · exact aux_clique sn H (by assumption) (mem_erase.mp hy).2
          (mem_inter.mpr ⟨sn.symm hv,hx⟩) (mem_erase.mp hy).1.symm
      · contradiction
    simp [aux,hx] at adj
  · intro x adj
    by_cases hx : x ∈ X
    · rw [aux,ite_eq_left hx] at adj
      obtain ⟨v,hv,hy⟩ := mem_biUnion.mp adj
      by_cases H : v ∈ X
      · rw [targets,ite_eq_left H,mem_singleton] at hy
        subst v
        exact sn.loopless _ hv
      rw [targets,ite_eq_right H] at hy
      split at hy <;> simp at hy
    simp [aux,hx] at adj

end PCF
