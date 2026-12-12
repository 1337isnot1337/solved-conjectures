# A determinant estimate for permanents at bounded Frobenius norm

**Extension.** The [moment theorem](small-entries.md) removes the Frobenius bound from the small-entry consequence below and also permits isolated large entries. The determinant comparison (1) on this page still assumes bounded Frobenius norm.

**12 December 2026. Partial result for [Gyires's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/56).** All matrices $A$ below are real, nonnegative and doubly stochastic of order $n$. Fix $R\ge1$ and suppose $`\sum_{ij} A_{ij}^2\le R`$. Define

```math
 d_n=n!/n^n,\qquad G=AA^T,\qquad
 H(G)=I-G+\mathop{\mathrm{diag}}(G),
```

where the last term retains the diagonal of $G$ and sets every other entry to zero. Write $`X\asymp_R Y`$ when the ratio lies between positive constants depending only on $R$. Then

```math
 \boxed{\quad
 \frac{\mathop{\mathrm{per}} A}{d_n}
 \asymp_R\frac1{\sqrt{n\det H(G)}}
 \asymp_R\frac{\mathop{\mathrm{per}} G}{d_n}.
 \quad} \tag{1}
```

There is no restriction on the support, spectral gap or largest entry in (1). The transpose satisfies the same comparison. In particular the two Gram permanents are at most $`C_R\mathop{\mathrm{per}}A`$. As a consequence, **for every $R$ there exists $`a_R\gt0`$ such that if also $`\max_{ij} A_{ij}\le a_R`$, then**

```math
 d_n\max\{\mathop{\mathrm{per}}(AA^T),\mathop{\mathrm{per}}(A^TA)\}
 \le(\mathop{\mathrm{per}} A)^2,
 \tag{2}
```

**with equality only at the flat matrix** $J$ with all entries $1/n$. This suffices for [Cheon and Wanless, Conjecture 20, equation (18)](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14), since permanent Cauchy–Schwarz bounds $`\mathop{\mathrm{per}}(A^2)`$ by the geometric mean of the two Gram permanents. The proof gives no absolute entry threshold independent of $R$. The unrestricted conjecture remains open here.

The [earlier determinant estimate](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/real-radius/dense_spectral_comparison.md) assumes entries at most $K/n$. It regularizes all small eigenvalues at the common scale $1/n$. That scale fails with very unequal components. For two flat blocks of sizes $b$ and $n-b$ with $`b\to\infty`$ and $`b/n\to0`$, the normalized permanent grows like $`\sqrt{2\pi b}`$ by Stirling. A common $1/n$ regularization on the centered subspace would give order $`\sqrt n`$. Formula (1) uses the diagonal of the Gram matrix to select the scale instead.

[Proof inputs and checks](AUDIT.md) · [Exact arithmetic](check.py)

## A partition with a uniform estimate

Put $K=I-G$. The matrix $G$ is symmetric, stochastic and positive semidefinite, with trace at most $R$. Thus $`0\preceq K\preceq I`$. Its energy is

```math
 \mathcal{E}(x)=x^T K x=\tfrac12\sum_{ij}G_{ij}(x_i-x_j)^2 .
```

We need a partition into $h$ nonempty classes, with $h$ bounded in terms of $R$, for which the orthogonal projection $E$ onto vectors constant in each class satisfies, with $F=I-E$,

```math
 K\succeq \kappa F,\qquad 0\lt\kappa\le 1. \tag{3}
```

We adapt the step approximation of [Kwok, Lau, Lee, Oveis Gharan and Trevisan, Lemma 3.1](https://arxiv.org/pdf/1301.5584#page=13). Take an integer $k\gt 2R$. A vector $x$ of positive energy can be approximated by a vector with at most $k+1$ values, with squared error at most $`2k\mathcal{E}(x)`$. Starting at the smallest coordinate, form consecutive intervals. From left endpoint $a$, increase the right endpoint $b$ up to the largest coordinate, stopping as soon as

```math
 \sum_i \big(\max(0,\min(x_i-a,b-x_i))\big)^2=2\mathcal{E}(x).
```

Repeat from that endpoint if values remain. The sum varies continuously. Each completed interval gives a tent function on the coordinates with energy at most $`\mathcal{E}(x)`$, since the tent is 1-Lipschitz. These nonzero vectors have disjoint supports. After normalization each has quadratic form for $G$ at least $1/2$. There cannot be $k$ of them, by the trace bound. Rounding each coordinate to the nearer endpoint of its interval now gives the approximation, including any final short interval. For zero energy, $x$ is constant on the components of the positive-weight graph, of which there are at most $R$ since each contributes an eigenvalue one of $G$.

Use this approximation on an orthonormal eigenbasis of $K$ for eigenvalues below $1/2$. There are fewer than $k$ vectors. Take the common refinement of their level partitions after rounding, so $`h\le(k+1)^k`$. For a linear combination of these eigenvectors the squared error after applying $F$ is at most $`2k^2`$ times its energy, by Cauchy–Schwarz and optimality of the orthogonal projection. For the orthogonal complement it is at most twice the energy. Splitting any vector into these two parts proves (3), for instance with $`\kappa=1/(4k^2+4)`$.

## The quantity measured by the partition

Let the classes $S_a$ have sizes $r_a$, and set $`D=\mathop{\mathrm{diag}}(r_1,\ldots,r_h)`$. Let $U$ have columns $`\mathbf1_{S_a}/\sqrt{r_a}`$, so $`UU^T=E`$. Define

```math
 s_{aj}=\sum_{i\in S_a}A_{ij},\qquad
 w_{ab}=\sum_j s_{aj}s_{bj}=\sum_{i\in S_a,\ l\in S_b}G_{il}
 \quad(a\ne b).
```

Let $L$ be the $h$-vertex Laplacian with these weights, and $T$ a maximum-weight spanning tree on the complete graph, allowing weight zero. Then $`U^T K U=D^{-1/2}LD^{-1/2}`$. Put

```math
 B=\left(\frac{\prod_a r_a}{n\prod_{ab\in T}(1+w_{ab})}\right)^{1/2}.
```

We claim $`B\asymp_R(n\det H(G))^{-1/2}`$. Here and below a one-vertex tree has empty product one.

Write $`H=H(G)`$. The diagonal of $G$ is strictly positive, so $H$ is positive definite. Its compression to the range of $F$ has determinant comparable to one. Indeed the eigenvalues there lie in $`[\kappa,2]`$, and the sum of their absolute deviations from one is at most $`2R`$ by the trace bounds on the two positive terms $G$ and $`\mathop{\mathrm{diag}}(G)`$ separately. The Schur complement on the range of $E$ is comparable as a quadratic form to the compression there. For $u=Eu$ and $v=Fv$,

```math
 u^T H u\le 2(u+v)^T H(u+v)+4\|v\|^2
 \le(2+4/\kappa)(u+v)^T H(u+v).
```

Minimize over $v$ and use $v=0$ for the reverse inequality. Since $h$ is bounded, the block determinant formula gives

```math
 \det H\asymp_R \det(U^T H U)
 =\frac{\det(L+\mathop{\mathrm{diag}}(v_a))}{\prod_a r_a},
 \qquad v_a=\sum_{i\in S_a}G_{ii}.
```

Here $`L+\mathop{\mathrm{diag}}(v_a)`$ is comparable to $L+I$ in quadratic form. The upper bound follows from $`v_a\le R`$. For the lower one join classes by edges of weight at least $`1/(2h^2)`$. Each connected component corresponds to a union $S$ of classes of total outgoing weight at most $1/2$. By positivity of $G$, its principal submatrix on $S$ has trace at least its Rayleigh quotient at the constant vector, which is at least $`1-1/(2|S|)\ge1/2`$. Thus some class in this component has $`v_a\ge1/(2h)`$. Each other coordinate is the sum of this coordinate and at most $h-1$ differences along joined edges. Squaring and summing proves the comparison by Cauchy–Schwarz.

Finally $`\det(I+L)\asymp_h\prod_{ab\in T}(1+w_{ab})`$. Adding weight one to every edge adds $h$ to every eigenvalue on the centered space. The product on that space after addition is $h$ times the sum of the tree products with weights $1+w_{ab}$, by the matrix-tree theorem. Greedy choice of a maximum spanning tree also maximizes the product, by applying the same ordering to $`\log(1+w_{ab})`$. This proves the claim.

## Lower bound for the original permanent

We use [the integer-table bound (2)](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/real-radius/dense_spectral_comparison.md#entropy-of-a-table-with-prescribed-means), based on [Sra's entropy averaging theorem](https://hexagonmath.org/pdf/2611.00118v1). For any partition into boundedly many row and column classes with sizes $r_a,c_b$, write $x_{ab}$ for the rectangle totals and $T'$ for a maximum-weight spanning tree on the complete bipartite graph of classes, with edge weights $x_{ab}$. Then

```math
 \left(\frac{\mathop{\mathrm{per}}A}{d_n}\right)^2
 \ge c_h\,
 \frac{\prod_a(1+r_a)\prod_b(1+c_b)}
 {(1+n)\prod_{ab\in T'}(1+x_{ab})},
```

where $`c_h\gt0`$ depends only on a common bound $h$ for the two numbers of classes.

Keep the row partition above. Assign each column $j$ to a label $b$ maximizing $s_{bj}$, breaking ties arbitrarily. Discard empty column classes. Each retained label has $`x_{bb}\ge x_{ab}`$ for every $a$, and $`x_{bb}\le c_b`$. The tree $T'$ can be chosen to include all these diagonal edges. To insert a missing one, delete the first edge leaving its column endpoint along the old path to its row endpoint. This preserves all previously inserted diagonal edges and cannot decrease total weight.

After contracting these edges we have a tree on the row labels. For every remaining edge from row label $a$ to column label $b$,

```math
 x_{ab}=\sum_{j\ \mathrm{assigned\ to}\ b}s_{aj}
 \le h\sum_j s_{aj}s_{bj}=h w_{ab}
```

because the winning sum is at least $1/h$. Cancel the diagonal factors against the column sizes and use the maximal product property of $T$. This proves $`\mathop{\mathrm{per}}A/d_n\ge c_R B`$, with a positive constant depending only on $R$.

## Upper bound for the square root of the Gram matrix

Put $Q=\sqrt G$, the positive semidefinite square root. It can have negative entries. We prove

```math
 \mathop{\mathrm{per}}Q/d_n\le C_R B. \tag{4}
```

First, $`I-Q\succeq K/2`$ by the scalar inequality on $[0,1]$. Writing $`Ex=x-Fx`$ gives $`EKE\preceq (2+2/\kappa)K`$ by (3) and $`K\preceq I`$. With $`\gamma=\kappa/32`$ we therefore have

```math
 W=Q+\gamma EKE\succeq0,\qquad
 I-W\succeq K/4\succeq(\kappa/4)F,\qquad
 \|W\|_F\le\sqrt R+\sqrt h.
```

We use the [Schur complement and block diagonal bound](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/extremal-graphs/dense_maxima.md#permanent-upper-bound-from-a-partition) on $W$. It gives $`W\preceq E+V`$, where $V$ is positive semidefinite and block diagonal, $`V=FVF`$, $`\|V\|_{\rm op}\le 1-\kappa/8`$ and $`\|V\|_F`$ is bounded in terms of $R$. To recall the construction, completing the square on the first summand of $`\mathop{\mathrm{ran}}E\oplus\mathop{\mathrm{ran}}F`$ gives $`W\preceq E+D_0`$ with

```math
 D_0=FWF+FWE\big(E(I-W)E\big)^\dagger EWF\preceq(1-\kappa/4)F .
```

The inverse is on the positive eigenspace, since the cross term vanishes on the kernel by positivity of $`I-W-(\kappa/4)F`$. The added term is positive of rank at most $h$ and norm at most one. Split $D_0$ at eigenvalue $`\kappa/(8h)`$. The higher part has bounded rank by the Frobenius bound. Project onto the direct sum over classes of the spans of the class restrictions of its eigenvectors. The higher part is bounded by $`1-\kappa/4`$ times this projection. The lower part is bounded by $h$ times its block diagonal by Cauchy–Schwarz on its positive square root. Adding the two bounds gives $V$ with the stated properties.

Consequently

```math
 Q\preceq U C U^T+V,\qquad
 C=I-\gamma D^{-1/2}LD^{-1/2}\succeq(1-\gamma)I .
```

Permanents increase in positive semidefinite order, since the permanent is a quadratic form of the tensor power on the normalized symmetrization of the coordinate basis tensor. Represent the upper permanent as the expectation of the product of squared moduli of centered proper complex Gaussians with the indicated covariance. This follows from Gaussian pairing. Take the vector to be $UZ+Y$, where $Z$ has covariance $C$ and $Y$ independently has covariance $V$.

Conditional on $Z$, the factors from distinct classes are independent. For class $a$ the conditional product expectation is

```math
 \sum_{j=0}^{r_a}\sigma_j(V_a)
       (|Z_a|^2/r_a)^{r_a-j},
```

where $V_a$ is its diagonal block, $`\sigma_0=1`$ and $`\sigma_j`$ is the sum of all order-$`j`$ subpermanents. This is the expansion by Gaussian pairing, with $`\sigma_j(V_a)\ge0`$ since it is an expected squared modulus of an elementary symmetric function. Choose $`1-\kappa/8\lt b\lt 1-\gamma`$. By [the centered coefficient estimate (2)](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/real-radius/hilbert_schmidt_limit.md#uniform-coefficient-estimate),

```math
 \sigma_j(V_a)\le C_R b^j\frac{r_a!}{(r_a-j)!\,r_a^j}.
```

Indeed the blocks have zero row and column sums, bounded Frobenius norm and operator norm strictly below $b$ by a fixed margin. Multiplying the expansions and dividing by $`\prod_a d_{r_a}`$ gives the upper bound

```math
 C_R^h\sum_{0\le j_a\le r_a} b^{\sum j_a}
 \mathbb E\prod_a \frac{|Z_a|^{2(r_a-j_a)}}{(r_a-j_a)!}.
 \tag{5}
```

We can recover all the missing powers in (5) even in very small classes. Conditional on the other coordinates, $Z_a$ is a proper complex Gaussian with some mean $z$ and variance $`v=1/(C^{-1})_{aa}\ge1-\gamma`$. Its conditional moment of order $2q$ divided by $q!$ is

```math
 \sum_{l=0}^q\binom ql v^{q-l}|z|^{2l}/l! .
```

This follows by expanding about the mean. Increasing $q$ by one multiplies the moment after factorial normalization by at least $v$, term by term. Thus each expectation in (5) is at most $`(1-\gamma)^{-\sum j_a}`$ times the expectation with all $j_a=0$. The geometric sums converge uniformly since $`b\lt1-\gamma`$ and $h$ is bounded.

The latter expectation is the probability that independent particles, starting with $r_a$ in class $a$, return to the same counts after one step of

```math
 P=D^{-1/2} C D^{1/2}=I-\gamma D^{-1}L.
```

Indeed, repeat each row and column of $C$ according to $r$. Its permanent is unchanged by the indicated diagonal similarity. Gaussian pairing gives the numerator of the expectation, and dividing the permanent for $P$ by $`\prod_a r_a!`$ forgets the ordering within output classes.

By Fourier inversion, the probability is at most the average over independent uniform angles of $`\prod_a|\sum_l P_{al}e^{it_l}|^{r_a}`$. Expand the squared modulus in each row. Retaining only the pairs involving its diagonal entry, which is at least $1-\gamma$, and using $`1-x\le e^{-x}`$, bounds the integrand by

```math
 \exp\left(-2\gamma(1-\gamma)\sum_{a\lt l}w_{al}
                   (1-\cos(t_a-t_l))\right).
```

Keep only the edges of $T$. Along the tree the differences modulo $`2\pi`$ are independent uniform angles, by integration from the leaves. Each integral is at most $`C_R/\sqrt{1+w_{al}}`$ by $`1-\cos t\ge2t^2/\pi^2`$ on $`[-\pi,\pi]`$. Finally Stirling gives $`\prod_a d_{r_a}/d_n\asymp_h(\prod_a r_a/n)^{1/2}`$. This proves (4).

## Comparing the three permanents

Write $`M=\mathop{\mathrm{per}}A/d_n`$ and $`S(G)=\mathop{\mathrm{per}}\sqrt G/d_n`$. The two bounds show $`S(G)\le C_R B\le C'_R M`$. The same applies to $`G'=A^TA`$, with its own partition. Applying Cauchy–Schwarz on the symmetric tensor power to a singular value decomposition of $A$ gives

```math
 M^2\le S(G)S(G').
```

In detail, use the unit symmetric tensor from the proof of (4) on the left and right of $`A^{\otimes n}`$, split each singular value into two square roots and apply Cauchy–Schwarz. The two squared norms are exactly the corresponding square-root permanents before normalization. Using $`S(G')\le C'_R M`$ now gives $`M\le C'_R S(G)\le C''_R B`$. Together with the lower bound this proves the first comparison in (1).

For the other comparison, $`G\preceq\sqrt G`$ gives $`\mathop{\mathrm{per}}G/d_n\le S(G)`$. For a lower bound apply the first comparison to the doubly stochastic matrix $G$ itself. We have $`\mathop{\mathrm{tr}}G^2\le R`$ and

```math
 H(G^2)\preceq H(G)+G-G^2,\qquad
 \det H(G^2)\le \det H(G)\exp(\mathop{\mathrm{tr}}(H(G)^{-1}(G-G^2)))
 \le e^R \det H(G).
```

Indeed $`G-G^2\succeq0`$ so the diagonal correction can only decrease. Use $`\log(1+t)\le t`$ on the positive relative increment, then write $`G-G^2=K^{1/2}G K^{1/2}`$ and use $`K^{1/2}H(G)^{-1}K^{1/2}\preceq I`$ because $`K\preceq H(G)`$. This proves (1).

## Strictness for sufficiently small entries

Suppose there are nonflat examples violating strictness in (2) along a sequence with bounded $R$ and $`v=\max A_{ij}\to0`$. Necessarily $`n\to\infty`$. If $`\|A-J\|_{\rm op}`$ stays below a fixed $`\rho\lt1`$, the [bounded Frobenius determinant asymptotic and its Gram consequence](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/real-radius/hilbert_schmidt_limit.md#consequences-and-limits) apply, since every row and column has squared norm at most $v$. This includes sequences tending to the flat matrix by its small-norm argument.

Otherwise pass to a subsequence with $`s=\|A-J\|_{\rm op}\to1`$. The smallest eigenvalue of $H(G)$ is at most $R/n$ by the constant vector, and the second smallest is at most $`1-s^2+v`$ by $`\mathop{\mathrm{diag}}(G)\preceq vI`$. The product of all remaining eigenvalues is at most $`\det(I+\mathop{\mathrm{diag}}(G))\le e^R`$ by eigenvalue monotonicity. Thus

```math
 n\det H(G)\le R e^R(1-s^2+v)\longrightarrow0.
```

By (1) we have $`M\to\infty`$, while both normalized Gram permanents are at most $`C_R M`$. This contradicts the proposed failure and completes the proof.
