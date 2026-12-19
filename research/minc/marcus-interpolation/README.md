# Marcus's inequality for orthogonal blocks

**Theorem.** Let $A$ be a complex Hermitian positive semidefinite matrix of order $mk$, divided into $m$ by $m$ blocks of size $k$, with $k\ge2$. Suppose each diagonal block is diagonal. Put $G_{ij}=\mathop{\mathrm{per}} A_{ij}$. Then

```math
\mathop{\mathrm{per}} A\ \ge\ \mathop{\mathrm{per}} |G|\ \ge\ \mathop{\mathrm{per}} G ,
```

where the modulus is entrywise. If every diagonal entry is positive, equality between the first and last quantities holds exactly when all off-diagonal blocks vanish. In fact the first inequality is strict whenever some off-diagonal block is nonzero and the diagonal entries are positive.

This is a **partial result** on [Marcus's conjecture](https://yair-lavi.com/mincs-list/conjecture-9/index.html), Minc's Conjecture 9. It treats all sizes and numbers of blocks under an orthogonality assumption *within* each block. Arbitrary positive semidefinite diagonal blocks remain outside the theorem. In particular, a general change of basis within a block need not preserve the permanents.

The argument uses [Zhang's Gaussian lower bound](https://arxiv.org/abs/2612.07595), a diagonal scaling of the cross blocks and [two entropy losses](entropy.md) for a random permutation of the blocks. The [scalar lemma](scalar.md) includes a short [integer verifier](scalar.py). See the [source and verification record](audit.md).

## Proof

Realize $A$ as the Gram matrix of vectors, with one group of $k$ vectors per block. If one vector vanishes, all three permanents vanish because of a zero row. Otherwise normalize all vectors. Each permanent scales by the same product of squared norms. The vectors in each group are now orthonormal.

The matrix $G$ is a Gram matrix with diagonal one. Indeed, take the unit symmetric tensors of the $k$ vectors of each group, summing over all orders and dividing by $`\sqrt{k!}`$. Their inner products are the cross-block permanents. In particular $C=|G|$ is symmetric, with diagonal one and entries $0\le c_{ij}\le1$. The second inequality follows from the triangle inequality. We do not assume $C$ is positive semidefinite.

We use [Lieb's permanent inequality](https://doi.org/10.1512/iumj.1967.16.16008). For a Gram matrix its permanent is at least the product of the permanents of any two complementary principal submatrices. To recall the mechanism, let $F,H$ be the products of the linear forms for the two pieces, with the Fischer norm giving monomial $z^\alpha$ squared norm $\alpha!$ and distinct monomials orthogonal. The squared norm of a product of linear forms is the permanent of their Gram matrix by expansion. Writing $M_F$ for multiplication and using the adjoint rule for differentiation gives

```math
M_F^* M_F
=\sum_\alpha \frac{1}{\alpha!}
 M_{\partial^\alpha F} M_{\partial^\alpha F}^* .
```

This is the product rule on monomials. The top derivatives alone contribute $`\|F\|^2 I`$. Testing on $H$ proves the comparison.

### Reduction to a random permutation

Suppose strictness fails with a nonzero off-diagonal block. Choose such an example with the fewest groups. If a group is orthogonal to all others, it can be removed from both permanents. Thus each vector group has some interaction with the others.

Consider any two groups and their cross block $U=A_{ij}$. Its operator norm is at most one as a cross Gram matrix of orthonormal systems. In the permanent of these two groups we may classify terms by the two equal-sized sets of rows which leave their own groups. The diagonal blocks are identities, so the terms for each choice sum to the squared modulus of the corresponding subpermanent of $U$. In particular, the empty choice, singletons and the full choice give, by [the contraction estimate](scaling.md),

```math
\mathop{\mathrm{per}} A[\text{groups }i,j]
\ge 1+\|U\|_F^2+c_{ij}^2
\ge (1+c_{ij})^2 .
```

Here $k\ge2$ makes the three sizes distinct and $`\|U\|_F^2\ge k c_{ij}`$. If $C$ has an isolated index (all off-diagonal entries there zero), use Lieb's inequality with this group and its complement. The first permanent on the complement is at least the permanent of its corresponding submatrix of $C$ by minimality, including equality for a block diagonal complement. If that complement has a nonzero cross block, the inequality is strict. Otherwise $\mathop{\mathrm{per}} C=1$, and any nonzero cross block gives strictness by the first pair bound and Lieb's inequality. Both possibilities are contradictions.

Draw a permutation $\sigma$ with probabilities proportional to $\prod_i c_{i,\sigma(i)}$. Write $\delta_{ij}$ for the probability that it fixes both $i,j$. Deleting the pair and using minimality on the remaining groups (empty permanent one) gives

```math
(1+c_{ij})^2\mathop{\mathrm{per}} C[-i,-j]
 \le \mathop{\mathrm{per}} A
 \le \mathop{\mathrm{per}} C,\qquad
\delta_{ij}\le\frac1{(1+c_{ij})^2}.
```

Here the deletion is principal. This is the pair hypothesis of the [entropy lemma](entropy.md).

### From individual vectors to groups

Index individual vectors by $a,b$, and write $I_i$ for group $i$. For $r>0$ let $x$ be the positive solution of $r=x^2/(1+x)$ and put $u(r)=x/(1+r)$. Define

```math
g(r)=2\left[\frac r{1+r}(x-\log(1+x))-
 \int_0^x\frac{t^2}{(1+t)^2}e^{-1/(t(1+t))}\,dt\right].
```

If each individual vector interacts with another, take the positive numbers $r_a$ from [Zhang, proof of Lemma 1.3, Step 1, and Lemma 1.4](https://arxiv.org/pdf/2612.07595v1). They satisfy, with $u_a=u(r_a)$,

```math
r_a u_a=\sum_{b\ne a}|A_{ab}|^2 u_b,\qquad
\log\mathop{\mathrm{per}} A\ge\frac12\sum_a g(r_a).
```

Only the balance equation is required for the lower bound, without any permutation marginal hypotheses or the conclusion of Chollet's conjecture. We include the [Gaussian argument](gaussian.md) to specify this input.

Each vector does interact with another one. Otherwise its row vanishes in every cross block and the group gives an isolated index in $C$.

Use the geometric means $v_i=(\prod_{a\in I_i} u_a)^{1/k}$ and let $R_i=\sum_{j\ne i}c_{ij}v_j/v_i$. By [diagonal scaling and Hölder](scaling.md),

```math
0\lt R_i\le\left(\prod_{a\in I_i} r_a\right)^{1/k}.
```

For every group the [entropy bound](entropy.md) gives a row contribution $m_i\log R_i+B_i$ to an upper bound on $\log\mathop{\mathrm{per}} C$, with $m_i$ the probability of moving $i$. The crucial point is that the [scalar comparison](scalar.md) gives $m_i\log r+B_i\lt g(r)$ for **every** $r>0$. We apply it to each individual $r_a$ in the group. Hence

```math
\log\mathop{\mathrm{per}} C
\le\sum_i(m_i\log R_i+B_i)
\le\frac1k\sum_i\sum_{a\in I_i}(m_i\log r_a+B_i)
\lt\frac1k\sum_a g(r_a)
\le\log\mathop{\mathrm{per}} A.
```

The last step uses $k\ge2$ and positivity of $g$, also immediate from the scalar lemma at zero movement. This contradicts the choice of example. Block diagonal matrices give equality by multiplication, completing the proof.
