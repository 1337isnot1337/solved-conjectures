# Lean formalization of the growing-facets Turán density

The Lean development proves the main theorem of [the written proof](PROOF.md) in full, with no unproved hypothesis. The rate $`k^{-1/10}`$ is preserved, with an explicit constant 100. The main statement is `TuranGrowingFacets.turanDensity_facets_bounds`.

**Lean excerpt**

```lean
theorem turanDensity_facets_bounds {r k : ℕ} (hk3 : 3 ≤ k) (hkr : k ≤ r + 1)
    {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) :
    (k : ℝ) / r * (1 - 100 * (k : ℝ) ^ (-(1 / 10) : ℝ)) ≤ turanDensity r H ∧
      turanDensity r H ≤ ((k : ℝ) - 1) / ((r : ℝ) + 1)
```

In words, let $`3\le k\le r+1`$ and let $`H`$ be any $`r`$-uniform hypergraph with $`k`$ edges on $`r+1`$ vertices. Then

```math
\frac{k}{r}\left(1-100k^{-1/10}\right)\ \le\ \pi(H)\ \le\ \frac{k-1}{r+1}.
```

Two consequences state the asymptotic equivalence.

- `turanDensity_facets_uniform`: for every $`\varepsilon\gt 0`$ there is a $`K`$ such that $`(1-\varepsilon)k/r\le\pi(H)\le k/r`$ whenever $`K\le k\le r+1`$. The bound $`K`$ does not depend on $`r`$.
- `turanDensity_facets_tendsto`: along any sequence of such hypergraphs with $`k_i\to\infty`$ edges and uniformities $`r_i`$, the ratio of $`\pi(H_i)`$ to $`k_i/r_i`$ tends to one. No condition relates the growth of $`k_i`$ and $`r_i`$.

## Definitions

- `Contains H F` means that an injection of vertices maps every edge of `H` to an edge of `F`.
- `ex r H n` is the largest number of edges of an `r`-uniform hypergraph on `Fin n` containing no copy of `H`.
- `turanDensity r H` is the limit of `ex r H n` divided by the binomial coefficient. The theorem `tendsto_turanDensity` proves that this limit exists for every forbidden hypergraph, by averaging over vertex deletions.
- `H` ranges over all `r`-uniform edge sets of size `k` on `Fin (r+1)`, so the choice of facets is immaterial. The theorem `not_contains_iff` proves that being `H`-free is the same as every $`(r+1)`$-set spanning fewer than `k` edges. The theorem `exists_facets` shows that such an `H` exists for every $`k\le r+1`$.

## Proof components

- **Sparse range** $`r\gt k^2`$. The theorem `sparse_lower` follows the written argument. It covers the maximal arc (`arc_line`, `arc_card`, `exists_arc`), the bound on every parent (`sel_cap`), the selection probability (`sparse_random`), and the union of copies (`exists_union`). Probabilities are counts over finite sample spaces.
- **Dense range** $`r\le k^2`$. The written proof cites Theorem 1.2 of [Pikhurko, Yang and Zhu](https://arxiv.org/abs/2610.11757v2) here. The Lean proof does not use that theorem. Instead `dense_lower` colors vertices by residues modulo $`k^2`$ and keeps an $`r`$-set when its color sum lies in a fixed set $`A`$ and every translate of $`-A`$ contains at most $`k-2`$ of its vertices. An exponential moment bound controls the sets lost.

The Lean version differs from the written construction in a few details.

- It works in the affine plane, with one extra linear equation that normalizes the kernel generator. The written proof uses the projective plane.
- It uses an anisotropic quadratic form over the base field in place of the norm from the quadratic extension.
- It uses first-moment counts in place of the exact full-rank probability, and an exponential moment bound in place of Chebyshev's inequality.
- It takes the copies in the union one at a time by averaging, in place of independent sampling.

## Scope

The lower bound is informative only when $`k\gt 100^{10}`$, since the factor $`1-100k^{-1/10}`$ is otherwise not positive. The formalization gives no leading constant for fixed $`k`$. In the dense range it proves the rate $`k^{-1/10}`$ and does not reproduce the sharper error term quoted from the literature.

The arithmetic corollary on prime multiples related to Erdős problem 538 is not formalized.

The three main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/TuranGrowingFacets.lean)
