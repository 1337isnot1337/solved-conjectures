import StarFourTailSingle
import StarFourTailZero
import StarFourTailFirst
import StarFourTailSecond

/-! # The rank cutoff and three final coordinates -/

namespace Stars.FourTail

variable {V : Type*} [DecidableEq V] [Fintype V] {F G : Finset V → Prop}

/-- At rank at least eight, the covering and nesting conditions force
rank at most nine and a transversal with two distinguished triples. -/
theorem structure_theorem (h : System F G) (large : 8 ≤ Fintype.card V) :
    Fintype.card V ≤ 9 ∧ (∀ x, ¬ F {x}) ∧ ∃ x y z, Transversal F G x y z := by
  have ns := no_singleton h large
  suffices out : Fintype.card V ≤ 9 ∧ ∃ x y z, Transversal F G x y z from
    ⟨out.1, ns, out.2⟩
  by_cases cover : Covered F G
  · obtain ⟨P, Q, bp, bq, pq⟩ := two_blocks h large ns cover
    exact case_two h large ns cover bp bq pq
  exact case_one h large ns cover

end Stars.FourTail
