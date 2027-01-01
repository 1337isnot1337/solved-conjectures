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

The three main theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/TuranGrowingFacets.lean)

## The corollary on prime multiples

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [prime-multiple formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3966) with Claude Sonnet 5.6.

[`TuranPrimeMultiples.lean`](../../lean/Conjectures/TuranPrimeMultiples.lean) proves the [corollary related to Erdős problem 538](PROOF.md#consequence-for-prime-multiples). With the density theorem this covers the whole of the written proof's two statements.

**Lean excerpt**

```lean
theorem mass_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (N s : ℕ) (P : Set ℕ), K ≤ s → K ≤ lam P N →
      (1 - ε) * (Real.log N * min 1 ((s : ℝ) / lam P N)) ≤ mass P s N ∧
      mass P s N ≤ (1 + ε) * (Real.log N * min 1 ((s : ℝ) / lam P N))
```

- `mass P s N` is the largest sum of `1 / a` over sets `A ⊆ {1, …, N}` for which every integer has at most `s` representations `p * a` with `p ∈ P` prime and `a ∈ A`.
- `lam P N` is the sum of `1 / p` over the primes `p ∈ P` with `p ≤ N`. Elements of `P` that are not prime play no role.
- `K` depends only on `ε`, so there is no condition on the relative growth of `s` and `lam P N`.

`mass_asymptotic_primes` is the version for all primes with `log (log N)` in place of `lam`. The Mertens estimate is reused from [`HallTenenbaumMinimum.sum_inv_primes_bounds`](../../lean/Conjectures/HallTenenbaumMinimum/Primes.lean). The lower bound averages over all orderings of one finite set of prime slots, as in the written proof. The moment bounds use explicit constants.

On 31 December 2026 we searched the shared `lean` package, the other branches and upstream pull requests and found no Lean for this corollary. [Blair's formalization](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean) proves a matching-order bound for a fixed cap, which is a different statement. [The source comparison](REVIEW.md#arithmetic-scope-and-priority) records Henriksson's related written theorem and formalization submission.

The Lean kernel replayed this module and its six project dependencies. A separate check expressed the cap as a count of pairs `(p, a)` with `p * a = m`, including products above `N`. It also checked that `mass` is the maximum over admissible sets and that `lam` sums reciprocals of the selected primes up to `N`. No independent human review is claimed.
