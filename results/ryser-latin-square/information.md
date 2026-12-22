# From small random commutators to an approximate eigenvector

This is the finite-dimensional argument used in the [inverse theorem](phases.md). The Hilbert space is complex, of dimension at most $n$, and the inner product is conjugate-linear in the first entry. All logarithms are natural.

**Lemma.** Let $U$ have a finitely supported distribution on unitaries, and $f$ be any unit vector. Let $m$ be a positive integer. Choose $t$ uniformly from $`1,\ldots,m`$. Given $t$, take $C$ and $W$ independent products of independent copies of the random unitary, with respective independent lengths distributed as $`\mathrm{Bin}(t-1,1/2)`$ and $`\mathrm{Bin}(m-t,1/2)`$. Use a fresh $U$ independent of these choices. Some unit vector $g$ satisfies

```math
\mathbb E_U\left(1-|\langle g,Ug\rangle|\right)
\le 4\sqrt{\frac{\log n}{m}}
+\frac12\mathbb E\|(UW-WU)Cf\|^2 .
```

The vector on the left is fixed before sampling the fresh unitary. In particular we can apply the lemma entirely inside an invariant subspace.

## A matrix inequality

Write $`P_x=xx^*`$ for the projection of a unit column vector. A state is a positive semidefinite matrix of trace one. For a state $R$ write $`S(R)=-\mathop{\mathrm{tr}} R\log R`$, with $`0\log 0=0`$. Its range is $`[0,\log n]`$ by scalar entropy of the eigenvalues.

Suppose $`R=\sum_b p_b R_b`$ is a mixture of states. Then for every unitary $V$,

```math
\sum_b p_b |\mathop{\mathrm{tr}} V(R_b-R)|^2
\le 4\left(S(R)-\sum_b p_b S(R_b)\right).
```

Here and below ignore terms with zero probability. To prove it, put $Q=R_b$, so its support lies in that of $R$. Take orthonormal eigenbases $x_i,y_j$ with eigenvalues $`q_i,r_j`$ for $Q,R$. In the expression

```math
\mathop{\mathrm{tr}} V(Q-R)=
\sum_{i,j}(q_i-r_j)\langle x_i,y_j\rangle\langle y_j,Vx_i\rangle
```

apply Cauchy–Schwarz with weights $`q_i+r_j`$, omitting simultaneous zeros. The factor $`\sum_{ij}(q_i+r_j)|\langle y_j,Vx_i\rangle|^2`$ equals two. In the other factor use

```math
\frac{(q-r)^2}{q+r}\le 2(q\log(q/r)-q+r).
```

For $`q,r>0`$ this follows from Taylor's formula for $`x\log x`$ since its second derivative on their interval is at least $`1/(q+r)`$. Take limits at zero, observing that $`r_j=0\lt q_i`$ gives orthogonal vectors. Thus the square of the trace is at most $`4\mathop{\mathrm{tr}} Q(\log Q-\log R)`$ with logs evaluated on their supports. Average over $b$ to obtain the inequality.

## Successive binary measurements

Independently sample $`U_1,\ldots,U_m`$ from the given distribution and $`z_1,\ldots,z_m`$ uniformly from the four fourth roots of unity. Start with the unit vector $f$. At step $t$, for current unit vector $g$ write $`U=U_t,z=z_t`$ and put

```math
K_b=(I+bzU)/2,\qquad b\in\{1,-1\}.
```

Choose $b$ with probability $`p_b=\|K_b g\|^2`$ and update the vector to $`K_b g/\sqrt{p_b}`$. The probabilities sum to one. In particular the vector reaching this step depends only on earlier choices. On forgetting the outcome, the update of the mean state is the linear map

```math
Q\longmapsto\sum_b K_b QK_b^*=(Q+UQU^*)/2,
```

which does not depend on $z$.

Temporarily fix the full sequence of unitaries and phases. For each prefix of outcomes let $R$ denote the conditional mean of the **final** vector's projection. Its two children at step $t$ have states $`R_b`$, and $`R=\sum p_b R_b`$. Put

```math
D_t=\sum_b b p_b\mathop{\mathrm{tr}} U_t(R_b-R).
```

By the matrix inequality and convexity of squared modulus, the expected $`|D_t|^2`$ at a node is bounded by four times the drop from its entropy to the mean child entropy. More precisely this is a pointwise bound on $`|D_t|^2`$ given the prefix. Average over prefixes and telescope from the root down to the pure final projections. Then also average over the unitaries and phases. We obtain

```math
\sum_{t=1}^m\mathbb E|D_t|^2\le 4\log n.
```

## What a single outcome reveals

Fix the earlier history, the current unitary $U$ and the future unitaries and phases. Let $W$ be the product in chronological order of application of the future unitaries retained by independent fair coins. By the forgotten-outcome formula,

```math
p_b R_b=\mathbb E_W W K_b P_g K_b^* W^*,
\qquad
R=\frac12\mathbb E_W W(P_g+U P_g U^*)W^* .
```

In particular $R$ is independent of $z$. The signed sum $`\sum_b bK_bP_gK_b^*`$ equals $`(zUP_g+\bar z P_g U^*)/2`$. Multiply $`D_t`$ by $z$ and average over this phase. Since $`\mathbb E z^2=0`$,

```math
2\mathbb E_z zD_t =
\mathbb E_W\langle WUg,UWg\rangle -
\overline{\langle g,Ug\rangle}\,\mathop{\mathrm{tr}} UR.
```

Take real parts and use $`|\mathop{\mathrm{tr}} UR|\le 1`$. This gives

```math
1-|\langle g,Ug\rangle|
\le 2\mathbb E_z |D_t|
+\frac12\mathbb E_W\|(UW-WU)g\|^2.
```

Average over the history and a uniform step. The first term is at most $`4\sqrt{\log(n)/m}`$ by the telescoped bound. In the second term the squared norm is linear in the projection $`P_g`$. Forgetting the past outcomes replaces this projection by the mean of $`P_{Cf}`$, with the independent coin product $C$ of the past unitaries. This is exactly the distribution in the lemma. The left side averages the claimed objective over the pre-step vectors $g$, because the current unitary is independent of all past choices. At least one such vector attains at most this average, proving the lemma.
