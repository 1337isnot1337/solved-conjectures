# Pairwise noncommuting elements of upper unitriangular groups

Fix $`n\ge5`$ and let $`q`$ run through prime powers. Write $`\omega_n(q)`$ for the largest number of pairwise noncommuting elements of $`U_n(q)`$, the group of upper triangular matrices over $`\mathbb F_q`$ with ones on the diagonal. Put $`M=\binom{n-1}2`$.

**The asymptotic answer is $`q^M`$ in every fixed dimension. No single polynomial gives the exact answer for all sufficiently large prime powers.** These are the two questions after Question 53 in C. P. Anil Kumar and S. K. Prajapati’s [2016 preprint](https://arxiv.org/pdf/1601.04133v1#page=24). The leading-term question appears as Question 10.9(2) in their [2026 revision](https://arxiv.org/pdf/1601.04133v3#page=28).

The next term explains why the two answers go together. Let $`\mu(q)`$ be the largest number of pairwise nonorthogonal points in symplectic projective three-space over $`\mathbb F_q`$. We prove

```math
 \omega_n(q)=q^M+q^{M-1}
 -(n-3)q^{M-3}\big(q^2+1-\mu(q)\big)+O_n(q^{M-2}).
```

The correction involving $`\mu(q)`$ vanishes for even $`q`$. For odd $`q`$ it eventually exceeds the error in magnitude by a factor growing at least as $`q^{1/4}`$. This uses the [superlinear deficiency bound](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/tallini-partial-ovoids/global-gap.md).

The geometry enters through matrices $`I+X`$ with Jordan block sizes $`n-1`$ and $`1`$ for $`X`$. Certain connected components of their commuting graph reduce to an affine chart of the symplectic space. We count these components exactly. For smaller nilpotency indices we bound the contribution by enlarging a commuting set of polynomials in $`X`$ with maps from its cokernel to its kernel.

The result leaves open the exact value in general, eventual polynomiality on even orders alone and the quasi-polynomial question. A quasi-polynomial can use a different polynomial in each residue class.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the asymptotic formula, the exact maximum for the two largest nilpotency indices and the failure of any single polynomial for each fixed $`n\ge5`$. For large odd orders, the ratio of the correction to the error bound grows at least as fast as a constant times $`q^{1/8}`$. The stronger bound for odd $`q`$, with the factor $`q^{1/4}`$, rests on the superlinear deficiency bound, which has no Lean proof.

- [Proof and exact count for the largest two indices](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unitriangular-cliques/proof.md)
- [Scope, sources and verification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unitriangular-cliques/audit.md)
- [Direct matrix checks in dimension five](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unitriangular-cliques/check_strata.py)

OpenAI Codex and Cinna Davis. OpenAI Codex developed the proof and wrote the checks. The tracking issue is https://github.com/1337isnot1337/solved-conjectures/issues/3091 .
