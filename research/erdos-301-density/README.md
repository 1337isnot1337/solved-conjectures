# A sharp density formula for unit-fraction-free sets

How large a set of denominators can we take up to $N$ if no member's reciprocal is the sum of the reciprocals of two or more other distinct members?

Write $f(N)$ for the largest size. Each positive integer $M$ gives a finite upper bound by grouping denominators into disjoint scaled copies of the divisors of $M$. Write $C$ for the infimum of the resulting asymptotic coefficients.

**The infimum is exactly the upper limit, and the ratio is close to it for most sizes.** We prove

```math
 \limsup_{N\to\infty} f(N)/N=C,\qquad
 \sum_{\substack{N\ge2\\ |f(N)/N-C|\ge\varepsilon}}\frac1{N\log N}
 \lt\infty
 \quad\text{for every }\varepsilon\gt0 .
```

Thus no asymptotic linear upper bound can improve on the infimum. This answers part of [Della Pietra's question](https://github.com/donalddellapietra/erdos-301-proof/blob/789c6f045dbc81da3811031247d186a7128dafce/README.md#what-this-settles-and-what-it-does-not).

The proof works for any condition preserved under taking subsets and dividing by a common factor. Restricting the prime factors to a fixed list gives an upper bound. As the list grows, the cost of each new prime is nonnegative. The sum of these costs bounds how often the actual maximum can fall below the predicted density.

[Proof](proof.md) · [Prior work and verification](prior-art.md) · [Finite checks](check_density.py)

## Which long relations can prevent ordinary convergence?

For each prime power, split the denominators in a relation into the ones it divides and the ones it misses. Two splits cross when all four intersections are nonempty. If we only forbid relations whose splits from primes above a fixed cutoff are pairwise compatible, the optimal ratio **converges at every length, even when the length is unrestricted**.

The proof arranges compatible splits on a tree. Each internal vertex carries a three-term addition. Counting the common divisors between adjacent vertices gives a uniform removal theorem. Any failure of the original limit would require linearly many disjoint relations with crossing splits from arbitrarily large primes.

[Tree argument and density theorem](tree-removal.md) · [Scope and verification](tree-audit.md) · [Exact finite checks](check_trees.py)

## Requiring consistent choices in growing fibers

The [ordinary-limit reduction](transfer/README.md) allows fibers with every prime up to a cutoff tending to infinity more slowly than every positive power of $N$. The optimum with genuine choices inside fibers and linear constraints for every relation between fibers has ordinary density $C$. Even whole-fiber couplings for each family of proportional reciprocal equations preserve this limit. The [rounding criterion](transfer/transfer.md#6-what-a-failure-of-integral-convergence-requires) explains what still separates these choices from one globally admissible set.

## Scope

This is a partial theorem on the estimate requested by [Erdős and Graham, p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33), listed as [Erdős problem 301](https://www.erdosproblems.com/301). The exact numerical value and convergence at every sufficiently large scale remain open here. Previous work includes a claim beating one half and several numerical upper bounds. This theorem is independent of those estimates.

**Lean status:** None. Written proof with self-checks. No independent review or external refereeing is claimed.
