# A spectral condition for failure of Property B

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

Consider a finite list of nonempty subsets $`E`$ of a finite vertex set. Each row has one forbidden sign $`\sigma_E\in\{-1,1\}`$. A signing fails the row if all its vertices have this sign. Call the list **infeasible** if every signing fails a row. Include each edge twice, once for each sign, to express failure of Property B.

For a law $`\pi`$ on the rows let $`b_i=\Pr_\pi(i\in E)`$. Write $`D=D(\pi)`$ for the symmetric matrix with zero diagonal and entries

```math
 D_{ij}=\Pr_\pi(i,j\in E)\quad(i\ne j).
```

Its trace norm $`\|D\|_*`$ is the sum of the absolute values of its eigenvalues. Define the weights and their reference law by

```math
 w_E=2^{-|E|},\quad W=\sum_E w_E,\quad q_E=w_E/W .
```

Use natural logarithms, with $`0\log0=0`$. Denote relative entropy by $`H(\pi\mid q)=\sum_E\pi_E\log(\pi_E/q_E)`$.

**Theorem.** For absolute constants $`c,\lambda>0`$ every infeasible list admits a single law $`\pi`$ with

```math
 \sum_{E\ni i}\sigma_E\pi_E=0\quad\text{for every }i,\qquad
 H(\pi\mid q)+\lambda\|D(\pi)\|_*\le\log(W/B),                         \tag{1}
```

where one can take $`B=1`$ for arbitrary sizes and $`B=c\sqrt n`$ if every row has size $`n`$.

Thus if $`m=M2^n`$ distinct $`n`$-sets lack Property B, there is a law on the sets with

```math
 H(\pi\mid\text{uniform})+\lambda\|D(\pi)\|_*
 \le\log\left(\frac{2M}{c\sqrt n}\right).                            \tag{2}
```

Indeed one may average the law in (1) with its sign reversal, preserving $`D`$ and only reducing entropy. Identifying the two copies of each set now preserves relative entropy.

For $`M=O(\sqrt n)`$, (2) bounds the trace norm by a constant while requiring entropy within a constant of $`\log m`$. These two conditions are compatible for some families of $`n`$-sets. For example, under the uniform law on all $`n`$-subsets of $`N`$ vertices, $`\|D\|_*=2n(n-1)/N`$ by diagonalizing the constant off-diagonal matrix. The number of sets in this example can be much larger than $`2^n\sqrt n`$. The unrestricted order in <https://www.erdosproblems.com/901> remains open here.

## Consequences

Write $`X`$ for the incidence vector of a random row. The matrix $`\mathbb E XX^{\mathsf T}=D+\mathop{\mathrm{diag}}(b)`$ dominates $`bb^{\mathsf T}`$, since their difference is a covariance matrix. Taking the Rayleigh quotient along $`b`$ gives

```math
 \sum_i b_i^2\le 1+\|D\|_*/2,
```

because the positive eigenvalues of $`D`$ sum to half its trace norm. The left side is the mean overlap of two independent draws. Also, for any pair weights $`x_{ij}=x_{ji}\ge0`$ with $`x_{ii}=0`$ and $`\sum_j x_{ij}\le1`$,

```math
 \mathbb E_\pi\sum_{i\lt j,\ i,j\in E}x_{ij}
 =\tfrac12\mathop{\mathrm{tr}}(Dx)\le\tfrac12\|D\|_* .
```

This follows by diagonalizing $`D`$ and using that the operator norm of $`x`$ is at most one. Both estimates hold simultaneously for the same law.

There is also a restriction on the span of the incidence vectors. For any orthogonal projection $`P`$,

```math
 \left|\mathbb E_\pi\|PX\|^2-\sum_i P_{ii} b_i\right|
 \le\|D\|_*/2.                                                       \tag{3}
```

Indeed the difference inside the absolute value is $`\mathop{\mathrm{tr}}(PD)`$, so use $`0\le P\le I`$ in a basis of eigenvectors of $`D`$. For a projection of rank $`r`$ we have $`\sum_i P_{ii}^2\le r`$. By Cauchy–Schwarz, writing $`J_0=\|D\|_*/2`$,

```math
 \mathbb E_\pi\|PX\|^2\le\sqrt{r(1+J_0)}+J_0 .
```

In particular, for $`M=O(\sqrt n)`$ and fixed $`0\lt\alpha\le1`$, every subspace of dimension $`o(n^2)`$ captures at least $`\alpha n`$ of the squared length on only $`o(1)`$ of the law. By (2), at least a constant fraction of the original sets must lie outside this event. Indeed, if a set of rows of law at least $`1/2`$ has uniform fraction $`u`$, grouping it and its complement in the entropy gives $`H(\pi\mid\text{uniform})\ge(\log(1/u))/2-\log 2`$.

## 1. A one-dimensional comparison

Let $`\phi,\Phi`$ be the standard normal density and distribution function. Use $`d=0`$ or $`d=1/2`$. Define

```math
 s(z)=\mathbf1_{\{z\ge-d\}}+\mathbf1_{\{z>d\}},\quad
 p=\Pr\{|Z|\le d\},\quad \mu=2\phi(d),\quad Z\sim N(0,1).
```

Let $`f(z)=\mathbf1_{\{|z|\le d\}}-p`$. There are absolute $`K>0`$ and $`t_0>0`$ such that for every $`u\in\mathbb R`$, $`0\le a\le1`$ and $`|t|\le t_0`$,

```math
 \int \phi(z)s(z)e^{tf(z)+uz-az^2/2}\,dz
 \le e^{K(a+t^2)}
 \int \phi(z-\mu)e^{uz-az^2/2}\,dz .                                 \tag{4}
```

For $`a=t=0`$, the ratio of the integrals is

```math
 e^{-\mu u}\big(\Phi(u+d)+\Phi(u-d)\big).
```

The logarithm of the parenthesis is strictly concave. In fact its argument has derivative $`g(u)=2\phi(u)e^{-d^2/2}\cosh(du)`$, with $`(\log g)''\le-1+d^2\lt0`$. Integrating $`g'(v)>g(v)g'(u)/g(u)`$ for $`v\lt u`$ gives strict concavity of the logarithm of the integral. The parenthesis equals one at zero and its derivative there is $`\mu`$. The log ratio therefore has a strict maximum zero there, with strictly negative second derivative.

Here are details for uniformity in $`u`$. Set $`v=u/(1+a)`$, $`\tau=1/\sqrt{1+a}`$. Completing squares shows that for $`|t|\le1`$ the ratio is at most

```math
 2 e^{1-\mu v+a\mu^2/(2(1+a))}\Phi((v+d)/\tau).
```

This tends to zero uniformly as $`|u|`$ tends to infinity. On the remaining compact range, the log ratio is smooth in the parameters by differentiation under the integral. Its derivative in $`t`$ at the origin is zero since $`\mathbb E[s(Z) f(Z)]=0`$ by symmetry. For $`a=0`$ it is thus bounded above near the origin by $`-c_1u^2+C_1|tu|+C_1t^2`$ with $`c_1>0`$. Away from zero in that compact range it stays negative for small $`|t|`$. Finally its derivative in $`a`$ is bounded on the compact range. This proves (4).

## 2. A correlated restriction

Choose any vector $`y`$ of vertex means and any real symmetric matrix $`C`$ with zero diagonal and operator norm at most $`1/2`$. Draw a Gaussian vector with mean $`y`$ and covariance $`I-C`$. Assign the sign of each coordinate of magnitude greater than $`d`$. Leave the others free. For a row $`E`$ of size $`k`$ let $`I_E`$ be the indicator that every assigned member has sign $`\sigma_E`$, and $`R_E`$ the number of free members. For an absolute constant $`A>0`$ put

```math
 g_C(E)=\frac{\mu^2}{2}\sum_{i,j\in E}C_{ij}
             -A\sum_{i,j\in E}C_{ij}^2,\qquad
 h_{C,y}(E)=g_C(E)-\mu\sigma_E\sum_{i\in E}y_i .
```

For $`|t|\le t_0`$ we claim

```math
 \mathbb E\left[I_E2^{-R_E}e^{t(R_E-pk)}\right]
 \le 2^{-k}\exp\big(-h_{C,y}(E)+Kkt^2\big).                           \tag{5}
```

Flip all the coordinates in the row if its forbidden sign is negative. Their mean is now $`m=\sigma_E y_E`$ and their covariance $`S=I-C_E`$, where $`C_E`$ is the principal submatrix. Up to null sets, the random variable in (5) multiplied by $`2^k`$ is the product of the factors $`s(z_i)e^{tf(z_i)}`$ at these new coordinates.

Divide the density of $`N(m,S)`$ by the product standard normal density. Call the ratio $`L(z)`$. In any one coordinate with the rest fixed it is a positive constant times $`e^{uz_i-az_i^2/2}`$ where $`a=(S^{-1}-I)_{ii}`$. These diagonal entries are in $`[0,1]`$. Indeed $`S^{-1}\le2I`$ and

```math
 S^{-1}-I=C_E+C_E^2(I-C_E)^{-1}.
```

The first term has zero diagonal, the second is positive semidefinite, and $`\mathop{\mathrm{tr}}(S^{-1}-I)\le2\sum_{i,j\in E} C_{ij}^2`$.

Use (4) one coordinate at a time, keeping the same $`L`$ throughout. The new product density is that of independent normals of mean $`\mu`$ and variance one. The cost is at most $`\exp(Kkt^2+2K\sum_{i,j\in E} C_{ij}^2)`$. The integral of $`L`$ against the new density is exactly

```math
 \mathbb E_{N(m,S)}\exp(\mu\mathbf1^{\mathsf T}z-k\mu^2/2)
 =\exp(\mu\mathbf1^{\mathsf T}m-\mu^2\mathbf1^{\mathsf T}C_E\mathbf1/2).
```

This proves (5) with $`A=2K`$. The comparison is uniform in the means, even for extremely unlikely rows.

## 3. Infeasibility gives a bound for every choice of means and covariance

We show that for every allowed $`C,y`$,

```math
 \sum_E w_E e^{-h_{C,y}(E)}\ge B.                                    \tag{6}
```

For arbitrary widths take $`d=0`$ and $`t=0`$. The union bound and (5) give (6) with $`B=1`$.

Now let all rows have size $`n`$ and take $`d=1/2`$. It suffices to consider sufficiently large $`n`$. Put

```math
 r=\frac{pn}{8\log n},\qquad s_0=\lfloor pn-r\rfloor,\qquad
 H_0=1/2+(\log s_0)/(4s_0).
```

Retain rows with $`I_E=1`$ and consider their free parts. Call a row regular if $`|R_E-pn|\le r`$. The regular sizes are in $`[s_0,s_0+s_0/\log s_0]`$. Apply (5) with $`t=0`$ for their expected weights. For all other rows,

```math
 \mathbb E[I_E H_0^{R_E}\mathbf1_{\{|R_E-pn|>r\}}]
 \le w_E e^{-h_{C,y}(E)} e^{-\Omega(n/\log^2 n)} .                    \tag{7}
```

Indeed $`(2H_0)^n=n^{O(1)}`$ and the two applications of (5) with $`t=\pm r/(2Kn)`$ cost at most $`2e^{-r^2/(4Kn)}`$ after the tail factor.

If the left side of (6) is less than $`c\sqrt n`$ for small enough absolute $`c`$, Markov's inequality gives a restriction with total regular weight at most $`10^{-30}\sqrt{s_0}`$ and total exceptional weight, using $`H_0^{R_E}`$, at most $`1/4`$. By the signed lemma of the companion `FINITE-PALETTE.md` the regular rows can be satisfied with probability at least $`0.9`$, while each exceptional row is violated with probability at most $`H_0^{R_E}`$ in the same procedure. The union bound gives a positive chance of satisfying all rows. This proves (6). For bounded $`n`$ use the arbitrary-width case of the theorem, decreasing $`c`$ as needed.

## 4. One law for all tests

Fix $`T>0`$ and maximize

```math
 -\log\sum_E q_E e^{-h_{C,y}(E)}
```

over the allowed matrices and $`\|y\|_2\le T`$. The domain is compact. At a maximizer let $`\pi_E`$ be proportional to $`q_E e^{-h_{C,y}(E)}`$. The objective equals $`H(\pi\mid q)+\mathbb E_\pi h_{C,y}`$. For any other allowed pair $`C',y'`$ in the domain, take the directional derivative toward it. This derivative is the expectation under $`\pi`$ of the corresponding derivative of $`h`$. By concavity of $`h`$ it is at least $`\mathbb E_\pi(h_{C',y'}-h_{C,y})`$, and by maximality it is nonpositive. Consequently (6) gives

```math
 H(\pi\mid q)+\mathbb E_\pi h_{C',y'}\le\log(W/B).                     \tag{8}
```

Set $`v_i=\sum_{E\ni i}\sigma_E\pi_E`$. Choose $`y'`$ in (8) to get $`\mu T\|v\|_2`$ from the mean term. Write $`J`$ for the matrix with the eigenvectors of $`D`$ and eigenvalues given by the signs of its eigenvalues, zero at zero. Choose

```math
 C'=\epsilon(J-\mathop{\mathrm{diag}}(J)).
```

Its norm is at most $`2\epsilon`$, and $`\mathop{\mathrm{tr}}(C'D)=\epsilon\|D\|_*`$. The matrix $`Q_{ij}=(C'_{ij})^2`$ has row sums at most $`4\epsilon^2`$, hence operator norm at most this value. Thus $`\mathop{\mathrm{tr}}(QD)\le4\epsilon^2\|D\|_*`$. Since the two matrix sums in $`g`$ count ordered pairs, (8) yields

```math
 H(\pi\mid q)+\left(\mu^2\epsilon/2-4A\epsilon^2\right)\|D\|_*
       +\mu T\|v\|_2\le\log(W/B).
```

Fix $`0\lt\epsilon\le1/4`$ small enough to make the bracket at least a common $`\lambda>0`$ for both choices of $`d`$. Take a convergent subsequence of the laws as $`T`$ tends to infinity. Continuity of the entropy and trace norm gives (1), including the exact balance at every vertex.

## Review and checks

An independent OpenAI Codex session checked the mathematical argument on 27 December 2026, taking the signed narrow-width lemma as given. The reviewer flagged a duplicated text fragment in the projection paragraph in the first copy and checked the corrected conclusion at SHA-256 `c0a4035fa8f7474e954031f22c2271e7868694e6e15719f5c403026e92885951`. The review covered the shift in (4), the matrix likelihood substitution, the exceptional sizes, the entropy argument and the consequences for projections. There is no formal verification.

The companion `check_spectrum.py` tests the one-dimensional comparison on a grid and the two-dimensional orthant case numerically. It also checks the spectral identities on finite incidence matrices and the directional derivative in Section 4. These tests illustrate the formulas. They do not supply the uniform estimates used in the proof.
