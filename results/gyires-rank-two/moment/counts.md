# An entropy bound for prescribed counts

Let $a$ be an $h$ by $n$ nonnegative array with column sums one and positive integer row sums $r_i$. Column $j$ describes a choice of a label $i$ with probabilities $a_{ij}$. Write $I(a)$ for the sum of the individual entropies minus the maximum joint entropy over laws with these marginals and **exactly** $r_i$ choices of label $i$. We use natural logarithms. Such laws exist by splitting each row into $r_i$ equal copies and using the Birkhoff–von Neumann theorem. Write

```math
 K(a)=\mathop{\mathrm{diag}}(r)-aa^T
```

for the covariance of the counts under independent choices. We prove, with absolute constants $C,\delta_0$ and for all $\delta\ge\delta_0$,

```math
 I(a)\le \tfrac12\log\det\big(2\pi(\delta I+K(a))\big)+Ch/\delta .
 \tag{1}
```

The dimension penalty $Ch/\delta$ will be used when the number of labels can grow. The regularization is on the counts themselves, before scaling by any class sizes.

Our [application](lower.md) uses (1) for partitions of the rows of a doubly stochastic matrix. First we record the scalar estimates, then the matrix inequality for a single coefficient extraction.

## Conditioning Bernoulli variables

Let the $B_l$ be independent Bernoulli variables with parameters $x_l$, $X=\sum_l B_l$, $r=\mathbb E X$ an integer and

```math
 t_l=1-x_l,\qquad d_l=x_l t_l,\qquad V=\sum_l d_l.
```

Write $P=\Pr(X=r)$ and, under conditioning on $X=r$, put $\xi_l=1-B_l$. For all sufficiently large absolute $\delta_0$ we have

```math
 P\ge(2\pi(V+\delta_0))^{-1/2},\qquad
 |\mathbb E\xi_l-t_l|\le C d_l/(1+V).
 \tag{2}
```

For $l\ne k$,

```math
 \mathbb E[(\xi_l-t_l)(\xi_k-t_k)]
   =-\frac{d_ld_k}{1+V}+O\left(\frac{d_ld_k}{(1+V)^2}\right).
 \tag{3}
```

These are estimates for rejective sampling, related to the expansions of [Hájek and Boistard, Lopuhaä and Ruiz-Gazen](https://arxiv.org/abs/1207.5654). We give the proof to keep both small parameters and parameters close to one in the error factors.

Remove a set $D$ of at most two variables and write $p_D(j)$ for the probability that the remaining sum is $r-j$. Direct expansion in the deleted indicators gives

```math
 \begin{aligned}
 P(\mathbb E\xi_l-t_l)&=d_l(p_{\{l\}}(0)-p_{\{l\}}(1)),
 \\ P\,\mathbb E[(\xi_l-t_l)(\xi_k-t_k)]&=
 d_l d_k(p_{\{l,k\}}(0)-2p_{\{l,k\}}(1)+p_{\{l,k\}}(2)).
 \end{aligned}
```

For bounded $V$, $P$ is bounded below. Indeed start at the more likely outcome in each trial, of total $m$. The probability of this vector is at least $e^{-4V}$ since the sum of the smaller probabilities is at most $2V$. If $r-m=b\ge0$, the lower-probability successes in the trials starting at zero have parameters summing to at least $b$. Their elementary symmetric function of order $b$ is at least one. In the ordered product sum without replacement, after $j$ picks the remaining sum is at least $b-j$, and we divide by $b!$. The odds are at least the parameters. Thus flipping just $b$ of these trials gives the lower bound. For $m\gt r$ interchange zeros and ones. This proves the required uniform estimates on bounded intervals after increasing constants.

For $V$ large, Fourier inversion for $p_D(j)$ uses the average on $[-\pi,\pi]$ of

```math
 e^{ij\theta} F_D(\theta),\qquad
 F_D(\theta)=e^{-ir\theta}\prod_{l\notin D}(t_l+x_l e^{i\theta}).
```

The modulus of $F_D$ is at most $e^{-c V\theta^2}$ by squaring each factor. For $|\theta|\le V^{-2/5}$,

```math
 \begin{aligned}
 \mathop{\mathrm{Re}}F_D(\theta)&=e^{-V\theta^2/2}
   \left[1+O(\theta^2+V\theta^4+V^2\theta^6)\right],
 \\ \mathop{\mathrm{Im}}F_D(\theta)&=e^{-V\theta^2/2}
   O(|\theta|+V|\theta|^3).
 \end{aligned}
```

Indeed the second derivative of the log of a factor is $-d_l e^{i\theta}/(t_l+x_l e^{i\theta})^2$. Its next two derivatives are $O(d_l)$ on $[-1/2,1/2]$. The omitted means and variances are bounded, and real and imaginary parts are even and odd respectively. Taylor expansion of the log and then exponentiation give the displayed estimates.

The complementary integral is exponentially small in $V^{1/5}$. In the central integral, take the real part after multiplying by $1$, $1-e^{i\theta}$, or $(1-e^{i\theta})^2$. The Gaussian average with the original $1/(2\pi)$ factor is $(2\pi V)^{-1/2}$. In units of this average the three integrals are respectively

```math
 1+O(1/V),\qquad O(1/V),\qquad -1/V+O(1/V^2).
```

For the last one the real multiplier is $-\theta^2+O(\theta^4)$ and the imaginary multiplier is $O(|\theta|^3)$. These bounds follow by integrating the listed powers of $\theta$. Taking $D$ empty for $P$ and using the two difference identities proves (2) and (3).

## Extracting one coefficient

For a homogeneous real stable polynomial $p$ with positive coefficients at every monomial of its degree, the exponent law at a point $y\gt0$ has probabilities proportional to the coefficients of $p(y_1 z_1,\ldots,y_h z_h)$. Denote its covariance by $K$. Absorb $y$ into the polynomial and normalize at $\mathbf1$. Suppose the last coordinate has integer mean $r$ strictly between zero and the degree. Denote the conditional covariance of the first $h-1$ coordinates at last exponent $r$ by $K_c$. In block notation write

```math
 K=\begin{pmatrix} K_b & -b\\ -b^T & V\end{pmatrix}.
```

We claim that some positive semidefinite $E$ of trace at most an absolute constant satisfies

```math
 K_c\preceq K_b-\frac{bb^T}{1+V}+E.
 \tag{4}
```

Use the [ternary determinantal representation](https://arxiv.org/abs/math/0304104), as in the [earlier trace argument](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac45b60691347df96148f9b9fdf7040afe/research/minc/finite-chord/stability.md#local-data-of-a-stable-polynomial). For each real direction $v$ with last coordinate zero,

```math
 p(u\mathbf1+s e_h+zv)=\det(uI+s X+z A(v)).
```

This applies since the homogeneous form is hyperbolic in the first direction by stability. The matrices are real symmetric. The common matrix $X$ may be taken diagonal with entries $x_l\in(0,1)$ by the univariate restriction and full support. It has trace $r$. The letter $X$ now denotes this matrix. The last exponent has the sum-of-Bernoulli law above. Put

```math
 M=I-X,\qquad R=M^{-1/2} A(v) M^{-1/2},\qquad
 T=M^{-1/2} A(v^2) M^{-1/2},
```

where $v^2$ is the coordinatewise square. Choose separate representations for $v$ and $v^2$. For each $i\lt h$ the matrix $R_i$ obtained from $v=e_i$ satisfies $0\preceq R_i\preceq I$, by nonnegativity of the directions $e_i$ and $\mathbf1-e_h-e_i$. In fact a negative eigenvalue in such a direction would give a zero of $p$ on a positive ray from $\mathbf1$.

We spell out the compatibility between separate representations. For every spectral projection $\Pi$ of $X$ onto a full eigenspace, $\mathop{\mathrm{tr}}(\Pi R)$ is linear in $v$, and $\mathop{\mathrm{tr}}((\Pi R\Pi)^2)$ is quadratic. Take the first and negative second derivatives of the log determinant in direction $v$ at $\mathbf1+s e_h$. The traces for $A(v)$ are obtained from the simple poles of the first derivative and the double poles of the negative second derivative, since distinct eigenvalues give distinct denominators $1+s x_l$. Scaling on an eigenspace converts $A(v)$ to $R$. In particular

```math
 \sum_{i\lt h}\mathop{\mathrm{tr}}(\Pi R_i)=\mathop{\mathrm{tr}}\Pi,
```

by the direction $\mathbf1-e_h$. Also $\mathop{\mathrm{tr}}(X A(v)^2)$ is a quadratic form, from the coefficient of $s z^2$ in the expansion of $\log p(\mathbf1+s e_h+zv)$. These facts require no common linear matrix pencil in all the variables.

Define three nonnegative quadratic forms in $v$ by

```math
 \begin{aligned}
 Q_1(v)&=\sum_l d_l T_{ll},
 \\ Q_2(v)&=\sum_{\Pi}d(\Pi)\mathop{\mathrm{tr}}((\Pi R\Pi)^2),
 \\ Q_3(v)&=\mathop{\mathrm{tr}}(X A(v)^2)
         =\sum_{l,k} d_l t_k R_{lk}^2 ,
 \end{aligned}
```

where $d(\Pi)=x_l(1-x_l)$ on that eigenspace. The first form is nonnegative because $v^2$ is a nonnegative direction. Each form has trace at most $V$. For $Q_1$ sum over the coordinate directions and use the projection trace identity. For $Q_2$ the squared compression of $R_i$ is at most the compression itself. For $Q_3$ use $A(e_i)^2\preceq A(e_i)$ and sum the traces against $X$ to obtain at most $\mathop{\mathrm{tr}}(XM)=V$. Notice also $\sum_l d_l R_{ll}^2\le Q_2(v)$.

**The conditional variance calculation.** Let $\rho_l=\mathbb E\xi_l$. In the determinant $\det(M+uX+z A(v))$, extracting $u^r$ and dividing by the value of that coefficient at $z=0$ gives

```math
 \mathbb E\det(I+z R_{J,J}),\qquad J=\{l:\xi_l=1\}.
```

This is expansion along the selected diagonal entries of $uX$. The same calculation works for the first derivative in direction $v^2$. A variance in direction $v$ is the second log derivative along the straight line in direction $v$ plus the first log derivative in direction $v^2$, by differentiating along the coordinatewise exponential. Consequently, with $m_l=R_{ll}$,

```math
 \begin{aligned}
 v^T K_b v &=\sum_l t_l T_{ll}-\sum_{l,k} t_l t_k R_{lk}^2,
 & b^T v&=\sum_l d_l m_l,
 \\ v^T K_c v &=\sum_l \rho_l T_{ll}
  -\sum_{l,k}\mathbb E[\xi_l\xi_k]R_{lk}^2
  +\mathop{\mathrm{Var}}\left(\sum_l\xi_l m_l\right).
 \end{aligned}
```

Here $v$ is identified with its first $h-1$ entries. The first line also follows directly by log differentiation of the original determinant. In the second line, combining the diagonal terms in the square sum and the variance gives $-\sum_l \rho_l^2 m_l^2$.

By (2), replacing $\rho_l$ by $t_l$ in the first term and these combined diagonal terms costs at most $C(Q_1+Q_2)/(1+V)$. For $l\ne k$, (2) and (3) give

```math
 |\mathbb E[\xi_l\xi_k]-t_l t_k|
 \le C (d_l t_k+d_k t_l)/(1+V),
```

since $d_l\le t_l$. Thus the off-diagonal square terms cost at most $C Q_3/(1+V)$. Finally

```math
 \mathop{\mathrm{Cov}}(\xi_l,\xi_k)
  =-d_l d_k/(1+V)+O(d_l d_k/(1+V)^2)\quad(l\ne k).
```

Restoring the missing diagonal of the leading term costs at most $Q_2/(1+V)$. The error sum is at most $C V Q_2/(1+V)^2$ by Cauchy–Schwarz on $\sum d_l|m_l|$. This proves (4) with error form $C(Q_1+Q_2+Q_3)/(1+V)$. Keeping $t_k$ in the bound on the off-diagonal squares is what permits using the trace of $Q_3$.

## A capacity inequality with a determinant

Choose $\delta_0\ge1$ large enough in (2). For all $\delta\ge\delta_0$, (4) implies

```math
 \det(\delta I+K_c)\le
 e^{C/\delta}\frac{\det(\delta I+K)}{\delta+V}.
 \tag{5}
```

Indeed the Schur complement with denominator $\delta+V$ is at least $\delta I$ since $K$ is positive semidefinite. Adding the error $E$ increases its log determinant by at most $\mathop{\mathrm{tr}} E/\delta$.

Let $p$ again be a homogeneous real stable polynomial with full positive support in $h$ variables, this time with arbitrary normalization. Write $K_p(y)$ for the covariance at $y$. For every positive integer vector $r$ summing to its degree,

```math
 [z^r]p\ \ge\ e^{-Ch/\delta}\inf_{y\gt0}
 \frac{p(y)y^{-r}}{\sqrt{\det(2\pi(\delta I+K_p(y)))}} .
 \tag{6}
```

In one variable this holds directly. Given the first $h-1$ coordinates of $y$, choose the last so that the last mean equals $r_h$. The mean varies continuously from zero to the total degree by full support. For $q=[z_h^{r_h}]p$ we have real stability by differentiation and specialization, and full positive support at the remaining degree. At the chosen point $q(y')y_h^{r_h}/p(y)$ is $P$ in (2), and the covariance for $q$ is $K_c$. Apply the induction hypothesis to $q$. At each $y'$ the loss of $\sqrt{2\pi(\delta+V)}$ from (2) cancels the gain in (5) including the change of dimension. Enlarging $C$ pays for $e^{C/(2\delta)}$. The infimum over all positive $y$ can only decrease the resulting lower bound. This proves (6).

## From coefficients to entropy

For a strictly positive column-stochastic array $q$ let $p_q(z)=\prod_j\sum_i q_{ij}z_i$ and $\mathcal D(a\Vert q)=\sum_{ij}a_{ij}\log(a_{ij}/q_{ij})$ with zero terms omitted. The exact entropy duality is

```math
 I(a)=\sup_q\left\{-\log[z^r]p_q-\mathcal D(a\Vert q)\right\}.
 \tag{7}
```

Indeed the coefficient is the total weight of all assignments with the prescribed counts. The log of this sum is the maximum of entropy plus expected log weight over their laws. The maximum entropy at fixed marginals is a closed concave function on the marginal polytope, by compactness and mixing. Concave duality therefore gives it as the infimum of these log sums minus the log weights paired with $a$. Adding constants to a column of the log weights has no effect, so normalizing each column gives (7). This argument includes boundary marginals.

Multiplying the rows of $q$ by $y_i$ and renormalizing the columns gives an array $u$. Then $K_{p_q}(y)=K(u)$, with the actual row sums of $u$ in the diagonal term, and

```math
 \mathcal D(a\Vert q)+\log(p_q(y)y^{-r})=\mathcal D(a\Vert u).
```

Use (6) in (7). It remains to bound
$\tfrac12\log\det(\delta I+K(u))-\mathcal D(a\Vert u)$ uniformly.

Factor $K(u)=B(u)B(u)^T$ using one column $\sqrt{u_{ij}u_{kj}}(e_i-e_k)$ for each $j$ and each $i\lt k$. For two probability vectors $x,y$ of affinity $w=\sum_i\sqrt{x_i y_i}$, the squared distance between the corresponding factors is at most

```math
 \sum_{i,k}(\sqrt{x_i x_k}-\sqrt{y_i y_k})^2=2(1-w^2)
 \le 2\mathcal D(x\Vert y),
```

by Jensen's inequality for the log. Thus $`\|B(u)-B(a)\|_F^2\le2\mathcal D(a\Vert u)`$. The gradient of $\tfrac12\log\det(\delta I+BB^T)$ is $(\delta I+BB^T)^{-1}B$, of Frobenius norm at most $\sqrt h/(2\sqrt\delta)$ by the singular values. The increase in the half log determinant minus the divergence is therefore at most

```math
 \sup_{t\ge0}(\sqrt{ht/(2\delta)}-t)=h/(8\delta).
```

This proves (1). The estimate applies to categorical choices with no lower bound on individual positive probabilities.
