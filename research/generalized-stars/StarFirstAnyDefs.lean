import StarNestedCost
import SuffixEntropy

/-!
# The two active positions 1 and b

The three estimates in Hyp correspond to paying b+1 costs of AB,
two costs of A, and c costs of B. The ambient rank is b+c.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n : ℕ}

def Eligible (R : Finset (Fin r → Fin n)) (A : ℕ) (x : Fin r) : Prop :=
  ∀ y : Fin r, y ≠ x → A < peak R {x} y

noncomputable def K (R : Finset (Fin r → Fin n)) (D : ℕ) (x : Fin r) : Finset (Fin r) :=
  univ.filter fun y => y ≠ x ∧ peak R {x} y ≤ D

def Free (R : Finset (Fin r → Fin n)) (D : ℕ) (T : Finset (Fin r)) : Prop :=
  ∀ S ⊆ T, S.Nonempty → ¬ safe R D S

structure Hyp (R : Finset (Fin r → Fin n)) (b c A B : ℕ) : Prop where
  size : r = b + c
  low : 3 ≤ b
  two : 2 ≤ c
  cb : c ≤ b
  apos : 1 < A
  bpos : 1 < B
  small : A*B < n
  ld : n^(r-b-1) * (A*B)^(b+1) < R.card
  la : n^(r-2) * A^2 < R.card
  lb : n^b * B^c < R.card

structure Facts (R : Finset (Fin r → Fin n)) (b c A B : ℕ) : Prop where
  start : ∃ x, Eligible R A x
  hit : ∀ x, Eligible R A x → ∀ S : Finset (Fin r), S.card = c → x ∉ S → safe R B S →
    ∃ y ∈ S, y ∈ K R (A*B) x
  lower : ∀ x, Eligible R A x → b-c+1 ≤ (K R (A*B) x).card
  miss : ∀ S : Finset (Fin r), S.card = c → ¬ safe R (A*B) S
  noPath : ∀ x y z : Fin r, y ≠ x → z ≠ y → z ≠ x →
    peak R {x} y ≤ A → peak R {y} z ≤ A → False

variable {R : Finset (Fin r → Fin n)} {D : ℕ} {x y : Fin r}

@[simp] theorem mem_K : y ∈ K R D x ↔ y ≠ x ∧ peak R {x} y ≤ D := by
  simp [K]

theorem arrow_out (hy : y ∈ K R D x) {S : Finset (Fin r)} (good : safe R D S)
    (hx : x ∉ S) : y ∉ S := by
  intro ys
  exact (good y ys).not_ge ((peak_mono R (singleton_subset_iff.mpr (mem_compl.mpr hx)) _).trans
    (mem_K.mp hy).2)

end Stars.FirstAny
