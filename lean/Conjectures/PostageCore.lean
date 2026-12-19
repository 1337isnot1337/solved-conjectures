import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

/-- An exact representation with repetitions allowed. -/
def Rep (A : Finset ℤ) (h : ℕ) (x : ℤ) :=
  ∃ f : Fin h → ℤ, (∀ i, f i ∈ A) ∧ ∑ i, f i = x

/-- The flag is true for nonnegative denominations and false for signed ones. -/
def Allowed (pos : Bool) (A : Finset ℤ) := pos = true → ∀ a ∈ A, 0 ≤ a

def Covers (A : Finset ℤ) (h n : ℕ) :=
  ∀ i : ℕ, i < n → Rep A h i

/-- Padding a sum with zeroes encodes the convention of at most h stamps.
The target range runs from 1 through n. -/
def Basis (pos : Bool) (A : Finset ℤ) (h n : ℕ) :=
  Allowed pos A ∧ Covers (insert 0 A) h (n+1)

def F (pos : Bool) (h n : ℕ) : ℕ := sInf {k | ∃ A, Basis pos A h n ∧ A.card = k}

theorem Rep.mono (hA : A ⊆ B) (ha : Rep A h x) : Rep B h x := by
  obtain ⟨f,hf,he⟩ := ha
  exact ⟨f,fun i => hA (hf i),he⟩

theorem Covers.mono (hs : A ⊆ B) (hc : Covers A h n) (hm : m ≤ n) : Covers B h m :=
  fun i hi => (hc i (lt_of_lt_of_le hi hm)).mono hs

theorem Allowed.union (ha : Allowed pos A) (hb : Allowed pos B) : Allowed pos (A ∪ B) :=
  fun h a hm => (mem_union.mp hm).elim (ha h a) (hb h a)

theorem Allowed.zero (ha : Allowed pos A) : Allowed pos (insert 0 A) := by
  intro h a hm
  rcases mem_insert.mp hm with rfl|h'
  · exact le_rfl
  · exact ha h a h'

theorem F_le (hb : Basis pos A h n) : F pos h n ≤ A.card :=
  Nat.sInf_le (show A.card ∈ {k | ∃ S, Basis pos S h n ∧ S.card = k} from ⟨A,hb,rfl⟩)

theorem full (pos : Bool) (hh : 0 < h) (n : ℕ) :
    Basis pos (Finset.Icc (0:ℤ) n) h n := by
  refine ⟨fun _ _ ha => (mem_Icc.mp ha).1,?_⟩
  intro i hi
  let j : Fin h := ⟨0,hh⟩
  refine ⟨fun k => if k = j then i else 0,?_,by simp⟩
  intro k
  dsimp only
  split
  · exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact mem_insert_self _ _

theorem attained (pos : Bool) (hh : 0 < h) (n : ℕ) :
    ∃ A, Basis pos A h n ∧ A.card = F pos h n :=
  Nat.sInf_mem (s:={k | ∃ A, Basis pos A h n ∧ A.card = k})
    ⟨_,_,full pos hh n,rfl⟩

theorem monotone (pos : Bool) (hh : 0 < h) : Monotone (F pos h) := by
  intro m n hmn
  obtain ⟨A,ha,he⟩ := attained pos hh n
  exact (F_le (n:=m) (A:=A) ⟨ha.1,ha.2.mono subset_rfl (by omega)⟩).trans_eq he

end
end Postage
