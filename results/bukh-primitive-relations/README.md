# Bukh’s conjecture on quadratic growth for matrices with few distinct entries

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3310](https://github.com/1337isnot1337/solved-conjectures/issues/3310)

Fix a nonempty finite set $`L=\{\alpha_1,\ldots,\alpha_k\}`$ of nonzero elements of a field. Write $`N(r,L)`$ for the largest order of a square matrix of rank at most $`r`$ with diagonal zero and off-diagonal entries in $`L`$. How fast can $`N(r,L)`$ grow?

[Boris Bukh, Theorem 3](https://arxiv.org/pdf/1508.00145v5#page=5) shows that superlinear growth occurs exactly when $`L`$ admits a primitive linear relation. This means there are integers $`A_i`$ with
```math
 \sum_i A_i=1,\qquad \sum_i A_i\alpha_i=0.
```
He asked [in Section 7](https://arxiv.org/pdf/1508.00145v5#page=23) whether this already guarantees quadratic growth as a lower bound.

**Yes.** Over every field, a primitive linear relation gives symmetric matrices of every order $`n`$ with rank $`O_L(\sqrt n)`$. Thus either $`N(r,L)\le k(r+1)`$ for all $`r`$, or $`N(r,L)=\Omega_L(r^2)`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-primitive-relations/PROOF.md) first prescribes the diagonal of a matrix whose off-diagonal entries are unit vectors. Cubics with roots on a six-point projective line give a diagonal with two coefficients equal to $`-2`$. An eight-by-eight table turns those into three coefficients equal to $`-1`$. Another table adds one negative unit at a time. The matrix entries can then be specialized to any field.

## An example where the exponent is sharp

Take indeterminates $`x,y,z`$ over $`\mathbb Q`$ and
```math
 L=\{x,y,z,2(x+y+z)/7\}.
```
The only primitive linear relation has coefficients $`(-2,-2,-2,7)`$, by comparing coefficients of the three indeterminates. Our theorem gives the quadratic lower bound. For the other direction specialize $`x=3/2`$ and $`y=z=1`$. Rank cannot increase because the vanishing minors are polynomial identities. The specialized entries off the diagonal now lie in $`\{1,3/2\}`$. For the specialized matrix $`M`$ the entrywise product of $`M-J`$ and $`M-3J/2`$ is $`3I/2`$, where $`J`$ is the all-ones matrix. This product has rank at most $`(r+1)^2`$ by expanding each factor into rank-one matrices. Thus $`N(r,L)=\Theta(r^2)`$ in this example.

[Earlier work and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-primitive-relations/PRIOR-ART.md) · [Independent review and hand checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-primitive-relations/REVIEW.md)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3749) with Claude Opus 5.6.

**Lean status:** full. The theorem, the dichotomy and the example are [proved in Lean](FORMALIZATION.md).
