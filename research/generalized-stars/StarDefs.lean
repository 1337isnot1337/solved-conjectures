import SuffixObstruction

/-! # Rooted generalized stars in a uniform family of finite sets

A node at level i has d i children. Level zero is a dummy parent with a
single child, the root. Each root-to-leaf path must be an edge, and the
subtrees below any one parent are disjoint. Extra host edges are allowed.
-/

namespace Stars
open Finset

def fan (d : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 1 else d i

variable {A : Type*} [DecidableEq A]

def used (c : A × Finset A) := insert c.1 c.2

/-- A continuation with k levels still to choose, P the vertices on the
prefix already chosen, U the set of all new vertices in the continuation.
At a step, a child consists of its label and the set of all its descendants. -/
inductive Branch (E : Finset (Finset A)) (d : ℕ → ℕ) :
    ℕ → Finset A → Finset A → Prop
  | leaf {P : Finset A} (edge : P ∈ E) : Branch E d 0 P ∅
  | step {k : ℕ} {P : Finset A} (C : Finset (A × Finset A))
      (count : C.card = fan d P.card)
      (fresh : ∀ c ∈ C, c.1 ∉ P ∧ c.1 ∉ c.2)
      (apart : (↑C : Set (A × Finset A)).PairwiseDisjoint used)
      (next : ∀ c ∈ C, Branch E d k (insert c.1 P) c.2) :
      Branch E d (k+1) P (C.biUnion used)

def HasStar (E : Finset (Finset A)) (r : ℕ) (d : ℕ → ℕ) : Prop :=
  ∃ U, Branch E d r ∅ U

def Uniform (E : Finset (Finset A)) (r : ℕ) : Prop :=
  ∀ e ∈ E, e.card = r

end Stars
