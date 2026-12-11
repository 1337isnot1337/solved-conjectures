# Sparse sets for one stage

Fix $`h\ge4`$, $`w=h-1`$ and $`\varepsilon\gt0`$. Call a positive integer admissible if all of its prime divisors belong to a fixed infinite set $`\mathcal P`$ of primes. In particular $`1`$ is admissible. A representation by $`w`$ elements will be called disjoint from another if the sets of integers used do not intersect.

We need an infinite set $`R`$ of positive integers, an infinite $`\mathcal P`$ and a number $`\alpha`$ satisfying

```math
\frac1w\lt\alpha\lt\min\left(\frac1{w-1},\frac1w+\varepsilon\right)
```

with the following properties.

**Size and uniqueness.** We have $`|R\cap[1,X]|=O(X^\alpha)`$, and $`R`$ is Sidon. Thus the unordered representations of any sum by a pair are unique when they exist, and every nonzero difference of two elements has at most one ordered representation.

**Short sums.** For $`1\le j\le w-1`$ the number of ordered representations of any integer as a sum of $`j`$ elements of $`R`$, with repetitions allowed, is uniformly bounded.

**Many disjoint representations.** Fix any admissible modulus $`q`$ and residue list $`r_1,\ldots,r_w`$. For $`z\equiv\sum_i r_i\pmod q`$ let $`d(z)`$ be the maximum number of pairwise disjoint representations

```math
z=t_1+\cdots+t_w,\qquad t_i\in R,\qquad t_i\equiv r_i\pmod q
```

in which the entries within each tuple are distinct. We require $`d(z)/(\log z)^2\to\infty`$ along this progression. The threshold can depend on $`q`$ and the list.

All three properties persist under finite deletions, since each deleted integer spoils at most one member of a disjoint family. The last property also implies that every class modulo an admissible modulus contains infinitely many members of $`R`$.

## Existence

For $`w=3`$ use the [residue refinement of Pilatte's construction](pilatte.md). The short-sums property is immediate from the Sidon condition.

For $`w\ge4`$ take all primes and use the [random construction](reservoir.md), choosing $`\alpha`$ close enough to $`1/w`$ that $`(w+3)\alpha\lt2`$. To count short sums, group equal terms, use the bounded count for distinct variables with the resulting positive multiplicities, and sum over the finitely many partitions of the positions. The proof there gives at least $`\tfrac12\lceil(\log z)^3\rceil-O(1)`$ disjoint representations.

Only the properties stated on this page will be needed, including after [thinning](thinning.md) removes a possibly infinite subset of $`R`$.

[Iteration](construction.md) · [Theorem](README.md)
