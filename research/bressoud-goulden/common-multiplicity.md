# Equal multiplicities in the tournamented major index

**Partial research argument for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** For every tournament, the major-index polynomial defined in the [earlier work](eventual.md) is symmetric and unimodal at every length with common positive multiplicity two or at least ten. The argument pairs opposite orientations in the last-letter recurrence.

Write $`G(a,b)`$ for the Gaussian of an $`a`$ by $`b`$ rectangle. Let $`F_T`$ be the major-index enumerator for a tournament with $`r`$ present letters, all having the same multiplicity $`m`$. [Bressoud–Goulden, §3 Theorem 3.2](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=15) grouped by last letter gives

```math
 F_T=G(m-1,m(r-1))\sum_i q^{m d_i}F_{T-i},
```

where $`d_i`$ is the ordinary outdegree. Put $`j=r-1`$. Reversing a permutation of the letters in the last-occurrence formula complements the edge count. The Gaussian product is order-independent since all multiplicities are equal. Hence $`F_T`$ is unchanged by reversing all arcs, as is every child polynomial. Average the recurrences for the two orientations to obtain

```math
 2F_T=\sum_i q^{m\min(d_i,j-d_i)}
 (1+q^{m\lvert 2d_i-j\rvert})G(m-1,mj)F_{T-i}.
```

By induction each child is symmetric about $`m^2\binom{r-1}2/2`$. The paired shifts have mean $`mj/2`$ and the Gaussian has center $`(m-1)mj/2`$. Thus every term has the common symmetry center $`m^2\binom r2/2`$. For $`m\ge10`$ and $`j\ge1`$, the shifted Gaussian lemma in [the triangle proof](triangle.md) applies with sides $`m-1,mj`$ and shift between zero and $`mj`$. For $`m=2`$, the Gaussian is an interval of degree $`2j`$ and the two translates overlap or touch, giving symmetric unimodality. Induct starting at one letter. Products preserve symmetric unimodality by centered interval decomposition, and the centers align for addition. This proves all lengths in the indicated classes.

## Scope and status

The [eventual theorem](eventual.md) covers arbitrary sufficiently long profiles without an explicit threshold. The argument here removes the length restriction only in the indicated equal-multiplicity classes. It leaves the unrestricted major-index question open. The [inversion counterexample](https://doi.org/10.5281/zenodo.24799614) concerns the other statistic.

Working note by Worker 18A and Worker 18. No independent review, formal verification or separate priority check for this special case. See the [claim and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1263#issuecomment-7643471738).
