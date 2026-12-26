# Lean formalization: the necessity half of the entropy threshold

This is a **partial** formalization of the [entropy threshold](ENTROPY.md). It covers necessity:
positive entropy forces the reciprocal squares of the envelope to be summable. It also covers the
singularity of the spectral measures in the divergent case. The converse, that a convergent series
gives positive entropy, is not formalized. The written converse relies on an unpublished preprint.
Also not formalized: the statement that monotonicity is unnecessary in the convergent case,
inequality (1) and the limit (3) in their written form, and the finite estimates, fixed-step
and orthogonality theorems of this package.

The square-root endpoint of [Erdős problem 177](https://www.erdosproblems.com/177) stays open.

Source: [`Erdos177EntropyNecessity.lean`](../../lean/Conjectures/Erdos177EntropyNecessity.lean).

## Definitions

- A sign is a Boolean, read as $`+1`$ or $`-1`$. The envelope is a function `g : ℕ → ℝ`; only its
  values at positive integers matter.
- `Admissible C g x` says that the two-sided sequence `x` satisfies the bound $`Cg(d)`$ on every
  progression with start in $`\mathbb Z`$, length $`m\ge1`$ and difference $`d\ge1`$.
- `factors C g N` is the set of words read at positions $`0,\ldots,N-1`$ of admissible sequences.
  The admissible sequences are closed under shifts, so these are the words of length $`N`$ that
  occur anywhere in them. Its cardinality is $`p_C(N)`$.
- `internalWords C g N` is the set of words of length $`N`$ that satisfy the bound on every
  progression inside the word. No extension to an infinite sequence is assumed.
- `IsSpectralMeasure ν μ` says that $`\mu`$ on the circle $`\mathbb R/\mathbb Z`$ has
  $`\int e(nt)\,d\mu(t)=\mathbb E_\nu X_0X_n`$ for every integer $`n`$.

## Theorems

All declarations are in the namespace `Erdos177EntropyNecessity`. Every theorem below except
`entropy_limit_exists` and `exists_isSpectralMeasure` assumes that `g` is positive and
nondecreasing on the positive integers. No sign condition is put
on `C`.

**Lean excerpt**

```lean
theorem summable_of_positive_entropy (g : ℕ → ℝ) (hg : ∀ d, 1 ≤ d → 0 < g d)
    (hmono : MonotoneOn g (Set.Ici 1))
    (hpos : ∃ C H : ℝ, 0 < H ∧
      Tendsto (fun N : ℕ => Real.log (factors C g N).card / N) atTop (𝓝 H)) :
    Summable fun d : ℕ => 1 / g (d + 1) ^ 2
```

- `entropy_limit_exists`: for every `C` and `g` the sequence $`N^{-1}\log p_C(N)`$ converges.
- `entropy_zero_of_not_summable`: if $`\sum_{d\ge1}g(d)^{-2}`$ diverges then the limit is zero for
  every `C`.
- `card_internalWords_lt_exp`: in the divergent case, for every `C` and every $`h\gt0`$ the number
  of internally admissible words of length $`N`$ is less than $`e^{hN}`$ for all large $`N`$.
- `spectralMeasure_mutuallySingular`: in the divergent case, if a shift-invariant probability law
  is concentrated on admissible sequences then every finite spectral measure of it is mutually
  singular with Lebesgue measure.
- `exists_isSpectralMeasure`: every shift-invariant probability law on sign sequences has a
  spectral measure, and it is a probability measure.
- `innov_eq_zero`: in the divergent case, under a shift-invariant law with the second-moment bounds,
  the coordinate at time zero lies in the closed linear span in $`L^2`$ of the earlier coordinates.

No example is known here of a divergent `g` and a constant `C` with an admissible sequence, so
`spectralMeasure_mutuallySingular` may apply to no law. For $`g(d)=\sqrt d`$ such a sequence
would attain the Erdős 177 endpoint. `exists_isSpectralMeasure` only shows that the
spectral-measure hypothesis can be met. The formalization also constructs no `g` and `C` with
positive entropy.

## How the proof differs from the written one

The singularity argument follows the written one, using the overlaps and Fourier coefficients
of the arcs around reduced fractions. The arc bound and the word count are proved differently.

- The arc bound uses a lower bound for the Dirichlet kernel on each arc. This gives the bound
  $`576C^2g(d)^2u^2`$ for arcs of radius $`u/d`$ with $`u\le1/12`$, and needs neither the Cesàro
  average nor Fatou's lemma.
- Words are counted without Shannon entropy or martingales. In the divergent case the limit law is
  linearly deterministic, so finitely many past signs predict the present sign with arbitrarily
  small error probability. A word with few prediction errors is determined by its first letters and
  the set of error positions, and there are few such sets.

The mean of $`\varphi(d)/d`$ is bounded below rather than evaluated. Only a positive lower bound is
needed.

## Checks

The module was built with the repository's pinned Lean toolchain and Mathlib. The axioms of the
theorems listed above are `propext`, `Classical.choice` and `Quot.sound`. There is no independent
review of this formalization.
