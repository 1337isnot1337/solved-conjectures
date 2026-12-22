import Conjectures.ABSSPartLoad

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {S : ι → Finset V} {B : ι → Finset (Perm V)}

/-- A finite permutation local lemma. Split local tests into the fibers of
the partial injection from each test's positions to its observed labels.
Only the total weight of tests meeting a position or label enters the bound.
The negative dependency argument uses transpositions, as in Lu and Székely,
https://people.math.sc.edu/lu/papers/randinj.pdf#page=4. -/
theorem permutation_lll (T : Finset ι) (S : ι → Finset V) (B : ι → Finset (Perm V))
    (l : Local T S B) (nonempty : ∀ i ∈ T, (S i).Nonempty)
    {r : ℝ} (row : ∀ x, (∑ i ∈ T, if x ∈ S i then vol (B i) else 0) ≤ r)
    (col : ∀ x, (∑ i ∈ T, vol ((B i).filter fun σ : Perm V => x ∈ (S i).image σ)) ≤ r)
    (small : ∀ i ∈ T, 8 * vol (S i) * r ≤ Fintype.card (Perm V)) :
    ∃ σ : Perm V, ∀ i ∈ T, σ ∉ B i := by
  have good : Rare (atoms T S B) Prod.snd (near T S B) := by
    refine ⟨?_,?_,fun _ m _ q h => remote m q h⟩
    · intro z m
      obtain ⟨x,u⟩ := nonempty z.1 (mem_atoms.mp m).1
      exact mem_filter.mpr ⟨m,Or.inl (not_disjoint_iff.mpr ⟨x,u,u⟩)⟩
    intro z m
    linarith only [near_load l row col m,small z.1 (mem_atoms.mp m).1]
  obtain ⟨σ,h⟩ := good.exists_good
  refine ⟨σ,?_⟩
  intro i hi m
  exact h (i,block (S i) σ) (mem_atoms.mpr ⟨hi,σ,m,rfl⟩) (block_self ..)
end
end ABSS.Part
