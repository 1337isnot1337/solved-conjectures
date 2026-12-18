import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

def unionOf (M : Finset (Finset α)) : Finset α := M.biUnion id

theorem mem_all : x ∈ unionOf M ↔ ∃ e ∈ M, x ∈ e := by
  simp [unionOf]

theorem under (he : e ∈ M) : e ⊆ unionOf M :=
  fun _ hx => mem_all.mpr ⟨e, he, hx⟩

theorem union_mono (h : M ⊆ N) : unionOf M ⊆ unionOf N := by
  intro x hx
  obtain ⟨e,he,hu⟩ := mem_all.mp hx
  exact under (h he) hu

@[simp] theorem union_empty : unionOf (∅ : Finset (Finset α)) = ∅ := by
  ext
  simp [mem_all]

@[simp] theorem union_insert (e : Finset α) (M : Finset (Finset α)) :
    unionOf (insert e M) = e ∪ unionOf M := by
  ext
  simp [mem_all]

@[simp] theorem union_union (M N : Finset (Finset α)) :
    unionOf (M ∪ N) = unionOf M ∪ unionOf N := by
  ext
  simp [mem_all,or_and_right,exists_or]

/-- The vertices may be any finite subset of an ambient type. -/
structure System (V : Finset α) (E : Finset (Finset α)) (r : ℕ) : Prop where
  inside : ∀ ⦃e⦄, e ∈ E → e ⊆ V
  uniform : ∀ ⦃e⦄, e ∈ E → e.card = r
  through : ∀ ⦃x⦄, x ∈ V → ∃ e ∈ E, x ∈ e

def Hits (E : Finset (Finset α)) (T : Finset α) :=
  ∀ ⦃e⦄, e ∈ E → ∃ x ∈ e, x ∈ T

def Transversal (V : Finset α) (E : Finset (Finset α)) (k : ℕ) :=
  (∃ T ⊆ V, Hits E T ∧ T.card = k) ∧ ∀ T ⊆ V, Hits E T → k ≤ T.card

def Contains (E : Finset (Finset α)) (U : Finset α) := ∃ e ∈ E, e ⊆ U

def Dense (V : Finset α) (E : Finset (Finset α)) (n : ℕ) :=
  ∀ U ⊆ V, n ≤ U.card → Contains E U

def Covers (V : Finset α) (E : Finset (Finset α)) (t : ℕ) :=
  ∃ M ⊆ E, M.card ≤ t ∧ V ⊆ unionOf M

def EdgeNumber (V : Finset α) (E : Finset (Finset α)) (t : ℕ) :=
  Covers V E t ∧ ∀ i, Covers V E i → t ≤ i

/-- The two parameters in the order used by Chung, Erdős and Graham. -/
def Parameters (V : Finset α) (E : Finset (Finset α)) (r k t : ℕ) :=
  System V E r ∧ Transversal V E k ∧ EdgeNumber V E t

theorem System.ground (g : System V E r) : unionOf E = V := by
  ext
  rw [mem_all]
  exact ⟨fun ⟨_,he,hx⟩ => g.inside he hx,fun hx => g.through hx⟩

theorem System.inside_of (g : System V E r) (h : M ⊆ E) : unionOf M ⊆ V :=
  g.ground ▸ union_mono h

end
end CoverProduct
