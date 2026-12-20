import Conjectures.MubayiRealize
import Conjectures.MubayiTreeOpt

/-! The scalar profile examples satisfy the uniform bounds on the two
polynomials of each normalized block. -/

namespace LiuMubayiNonjump.Canopy

variable {b a d : ℕ} {T : Tree} {R : Rooted}

theorem blocks_upper (h : Realizes T R) {z : ℝ} {x : Axes b a d → ℝ}
    {w : ∀ i, (blocks R b a d i).V → ℝ} (hw : Valid (blocks R b a d) z x w) :
    ∀ i, let p := Pol (blocks R b a d i).edges (w i)
         let q := Pol (blocks R b a d i).link (w i)
         (p ≤ g ∧ q ≤ 1/4) ∨ (p ≤ 1/27 ∧ q ≤ 1/3) := by
  rintro (i|j|k)
  · let y : R.V → ℝ := w (.inl i)
    have hy : y ∈ Simp R.V := hw.weights (.inl i)
    left
    refine ⟨(h.upper _ hy).range.2,?_⟩
    change Pol (treeBlock R).link y ≤ 1/4
    rw [tree_link R y hy]
    nlinarith only [sq_nonneg (y R.top - 1/2)]
  · exact Or.inr (triple_upper _ (hw.weights (.inr (.inl j))))
  · let y : single.V → ℝ := w (.inr (.inr k))
    left
    change Pol single.edges y ≤ g ∧ Pol single.link y ≤ 1/4
    rw [(single_zero y).1, (single_zero y).2]
    norm_num [g]

end LiuMubayiNonjump.Canopy
