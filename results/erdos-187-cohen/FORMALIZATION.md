# Lean formalization of the coloring for Cohen's question

The target is the theorem in [PROOF.md](PROOF.md) and the negative answer to the [rate question](README.md#rate-question) of Erdős problem 187. Both are proved in full, with the written rate $`O(\log d/\log\log d)`$ and without any assumed external theorem.

The final statements are in the namespace `Erdos187Cohen`.

- `exists_coloring_progression_bound`: there are one coloring $`c`$ of the integers with two colors and constants $`C\gt 0`$ and $`D`$ such that, for every $`d\ge D`$, every monochromatic progression with common difference $`d`$ has at most $`C\log d/\log\log d`$ terms.
- `exists_coloring_maxLength_bound`: the same bound for the supremum $`L_c(d)`$ of the lengths, which is in particular finite for $`d\ge D`$.
- `exists_coloring_maxLength_little_o`: one coloring satisfies $`L_c(d)\le\varepsilon\log d`$ for every $`\varepsilon\gt 0`$ and all $`d`$ large in terms of $`\varepsilon`$.
- `cohen_logarithmic_guarantee_false`: there is no $`a\gt 0`$ such that every two-coloring $`c`$ satisfies $`L_c(d)\ge a\log d`$ for infinitely many positive $`d`$.

**Lean excerpt**

```lean
def IsMonoAP (c : ℤ → Bool) (a : ℤ) (d k : ℕ) : Prop :=
  ∀ s < k, ∀ t < k, c (a + (s : ℤ) * d) = c (a + (t : ℤ) * d)

noncomputable def maxLength (c : ℤ → Bool) (d : ℕ) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ∃ a : ℤ, IsMonoAP c a d k), (k : ℕ∞)

theorem cohen_logarithmic_guarantee_false :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ c : ℤ → Bool,
      {d : ℕ | 0 < d ∧ ENNReal.ofReal (a * Real.log d) ≤ (maxLength c d : ENNReal)}.Infinite
```

`IsMonoAP c a d k` says that the $`k`$ terms $`a,a+d,\dots,a+(k-1)d`$ have the same color. `maxLength c d` models $`L_c(d)`$ as a supremum in the extended naturals, so an unbounded set of lengths gives infinity and not a default value. The comparison with $`a\log d`$ takes place in the extended nonnegative reals. Logarithms are natural.

The argument follows the written proof with different explicit parameters. Level $`j\ge 1000`$ has length scale $`2^{40j}`$ and treats the differences from $`2^{\alpha_j}`$ up to $`2^{\alpha_{j+1}}`$, where

```math
\alpha_j=j\,2^{40j-200}.
```

The color of an integer is an outer color of the tuple of its labels at all levels plus a sum of sparse bits modulo two. The sparse bits depend on a box and a squared-norm band. The formal proof has these parts.

- The bound on runs within a box by the number of distinct positive keys, and the bound on changes when the top coordinate moves slowly.
- Short descriptions of the words of labels, boxes and norm bands, counted through sign patterns of affine functions and floor words.
- The choice of the sparse bits by counting assignments. The finite sets of assignments replace the probability spaces.
- The choice of the outer coloring by a counting form of the local lemma, proved in the module. One family of tests treats short returns with many labels. The other treats blocks of distinct labels between long returns.
- Compactness, which turns the colorings of finite intervals into one coloring of all integers.

The proof gives $`C=164\cdot 2^{200}`$ and $`D=2^{\alpha_{1000}}`$. These values come from the convenient choice of parameters and are not optimized.

The module does not cover the paragraph on stability under sparse changes in [Section 8](PROOF.md#8-passing-to-one-coloring). The statement there and in the [landing page](README.md#rate-question) that long progressions contain many terms of each color is therefore proved only in writing. The Lean theorems show that such progressions are not monochromatic, so they contain at least one term of each color. The module proves no lower bound for $`L_c(d)`$, and the best possible growth rate remains open.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/Erdos187Cohen.lean), with the supporting files [Basic](../../lean/Conjectures/Erdos187Cohen/Basic.lean), [Local](../../lean/Conjectures/Erdos187Cohen/Local.lean), [Level](../../lean/Conjectures/Erdos187Cohen/Level.lean), [Runs](../../lean/Conjectures/Erdos187Cohen/Runs.lean), [Changes](../../lean/Conjectures/Erdos187Cohen/Changes.lean), [Words](../../lean/Conjectures/Erdos187Cohen/Words.lean), [KeyWords](../../lean/Conjectures/Erdos187Cohen/KeyWords.lean), [Labels](../../lean/Conjectures/Erdos187Cohen/Labels.lean), [Params](../../lean/Conjectures/Erdos187Cohen/Params.lean), [Costs](../../lean/Conjectures/Erdos187Cohen/Costs.lean), [Sparse](../../lean/Conjectures/Erdos187Cohen/Sparse.lean), [Pert](../../lean/Conjectures/Erdos187Cohen/Pert.lean) and [Finite](../../lean/Conjectures/Erdos187Cohen/Finite.lean).
