import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Minimal

/-!
# PS ear-decomposable complexes and pure O-sequences: definitions

The definitions follow Sections 1.1 to 1.3 of Klee and Nugent, *Pure O-sequences arising from
2-dimensional PS ear-decomposable simplicial complexes*.

A simplicial complex on vertices of the type `V` is the finite set of its faces, a
`Finset (Finset V)`. The empty face is a member. The dimension of a face is one less than its
number of vertices, and `d` always denotes the dimension of the complex plus one.
-/

namespace PsEarPurity

open Finset

/-! ### Complexes -/

section Complexes

variable {V : Type*} [DecidableEq V]

/-- The simplex on the vertex set `U`: all subsets of `U`. -/
def simplex (U : Finset V) : Finset (Finset V) := U.powerset

/-- The boundary of the simplex on the nonempty vertex set `U`: all proper subsets of `U`. For one
vertex this is `{∅}`, the convention of the paper. -/
def simplexBoundary (U : Finset V) : Finset (Finset V) := U.ssubsets

/-- The join of two complexes: all unions of a face of the first and a face of the second. It is
used only for complexes on disjoint vertex sets. -/
def join (A B : Finset (Finset V)) : Finset (Finset V) := image₂ (· ∪ ·) A B

/-- The join of the boundaries of the simplices on the sets of a list. The empty join is `{∅}`. -/
def joinBoundaries : List (Finset V) → Finset (Finset V)
  | [] => {∅}
  | B :: L => join (simplexBoundary B) (joinBoundaries L)

/-- The sets of the list are nonempty and pairwise disjoint. -/
def Blocks (L : List (Finset V)) : Prop := (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint

/-- Every facet of the complex has `d` vertices, so the complex is pure of dimension `d - 1`. -/
def IsPureComplex (d : ℕ) (Δ : Finset (Finset V)) : Prop := ∀ s, Maximal (· ∈ Δ) s → #s = d

/-- Definition 1.1: a PS sphere of dimension `d - 1` is a join of boundaries of simplices. -/
def IsPSSphere (d : ℕ) (S : Finset (Finset V)) : Prop :=
  ∃ L, Blocks L ∧ S = joinBoundaries L ∧ IsPureComplex d S

/-- Definition 1.1: `E` is a PS ball of dimension `d - 1`, the join of a nonempty simplex and a PS
sphere, and `bd` is its boundary, in which the simplex is replaced by its boundary. By
`IsPSBall.boundary_unique` the ball determines `bd`. -/
def IsPSBall (d : ℕ) (E bd : Finset (Finset V)) : Prop :=
  ∃ U L, Blocks (U :: L) ∧ E = join (simplex U) (joinBoundaries L) ∧
    bd = join (simplexBoundary U) (joinBoundaries L) ∧ IsPureComplex d E

/-- Definition 1.2: `Δ` is the union of the pieces `P 0, …, P t`. The first one is a PS sphere of
dimension `d - 1`, the others are PS balls of dimension `d - 1`, and each ball meets the union of
the earlier pieces exactly in its boundary. -/
structure IsEarDecomposition (d t : ℕ) (P : ℕ → Finset (Finset V)) (Δ : Finset (Finset V)) :
    Prop where
  union : Δ = (range (t + 1)).biUnion P
  sphere : IsPSSphere d (P 0)
  ball : ∀ j, 1 ≤ j → j ≤ t → IsPSBall d (P j) (P j ∩ (range j).biUnion P)

/-- `Δ` has a PS ear decomposition with exactly `t` balls after the initial sphere. -/
def HasEars (d t : ℕ) (Δ : Finset (Finset V)) : Prop := ∃ P, IsEarDecomposition d t P Δ

/-- `Δ` is a PS ear-decomposable complex of dimension `d - 1`. -/
def IsPSEarDecomposable (d : ℕ) (Δ : Finset (Finset V)) : Prop := ∃ t, HasEars d t Δ

/-- The set of vertices of a complex. -/
def vertices (Δ : Finset (Finset V)) : Finset V := Δ.biUnion id

omit [DecidableEq V] in
/-- The number `f_{i-1}` of faces with `i` vertices. -/
def faceCount (Δ : Finset (Finset V)) (i : ℕ) : ℕ := #{s ∈ Δ | #s = i}

omit [DecidableEq V] in
/-- The entry `h_j = ∑_{i ≤ j} (-1)^(j-i) C(d-i, d-j) f_{i-1}` of the h-vector of a complex of
dimension `d - 1`, for `j ≤ d`. -/
def hVector (d : ℕ) (Δ : Finset (Finset V)) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (-1) ^ (j - i) * ((d - i).choose (d - j) : ℤ) * faceCount Δ i

end Complexes

/-! ### Multicomplexes -/

section Multicomplexes

variable {ι : Type*} [Fintype ι]

/-- The degree of the monomial with exponents `v`. -/
def deg (v : ι → ℕ) : ℕ := ∑ i, v i

/-- `M` is a nonempty finite set of monomials, given by their exponents, that is closed under
divisors and whose maximal members all have degree `d`: a pure multicomplex, also called a pure
order ideal. -/
structure IsPureMulticomplex (d : ℕ) (M : Finset (ι → ℕ)) : Prop where
  nonempty : M.Nonempty
  lower : ∀ v ∈ M, ∀ w, w ≤ v → w ∈ M
  deg_eq : ∀ v, Maximal (· ∈ M) v → deg v = d

/-- The number of monomials of degree `j`. -/
def degreeCount (M : Finset (ι → ℕ)) (j : ℕ) : ℕ := #{v ∈ M | deg v = j}

/-- The vector `(h_0, …, h_d)` is a pure O-sequence: it counts by degree the monomials of a pure
multicomplex whose maximal degree is `d`, in some finite number of variables. -/
def IsPureOSequence (d : ℕ) (h : ℕ → ℤ) : Prop :=
  ∃ (n : ℕ) (M : Finset (Fin n → ℕ)), IsPureMulticomplex d M ∧
    ∀ j ≤ d, h j = degreeCount M j

end Multicomplexes

end PsEarPurity
