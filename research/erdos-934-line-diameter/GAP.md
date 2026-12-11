# A strict improvement on the three-halves coefficient

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Erdős #934](https://www.erdosproblems.com/934) · [Limit theorem](README.md) · [Sources](SOURCES.md)

**Research note, 11 December 2026.** Written argument, without independent review or formal verification. This concerns the number of **all** edges of a graph satisfying the line diameter condition. The [marked-edge extension](MARKED.md) uses the robust estimate proved below.

**Theorem.** Let $`t\ge2`$ be an integer, let $`k=t-1`$, and let $`G`$ be a finite simple graph of maximum degree at most $`d`$ with $`m\gt0`$ edges. If the diameter of its line graph is at most $`t`$, then

```math
m\le\frac{3d^t}{2(1+4^{-k}/400)}.
```

In particular each fixed diameter admits an upper coefficient strictly smaller than $`3/2`$. The saving is small and depends on the diameter. For comparison, [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang, Theorem 6](https://arxiv.org/pdf/2103.11898#page=3) have an upper bound with coefficient $`3/2`$ and lower-order savings. Their estimate can be better at finite degrees. At diameter two much stronger bounds are known. This theorem leaves the proposed sharp bounds at diameters three and above unsettled.

The proof first shows that near equality forces the support of a walk kernel, after centering, to be nearly an eigenfunction with eigenvalue $`-1/2`$. Then the squared correlations of its rows give a second kernel with nonnegative spectral weights. The constant eigenfunction alone forces more mass in an even moment than near equality allows.

## 1. The support and a deficit inequality

Discard isolated vertices. Let $`P`$ be simple random walk on $`G`$ with stationary probability $`\pi(x)=\deg(x)/(2m)`$. Kernels are functions on vertex pairs. Take integrals, inner products and norms under $`\pi\otimes\pi`$, using just $`\pi`$ for functions of one variable. The symmetric transition densities are

```math
K_j(x,y)=\frac{P^j(x,y)}{\pi(y)} \qquad (j\ge0).
```

Write $`PH`$ for averaging a kernel $`H`$ over a random step from its first argument, and $`HP`$ for the same operation on its second argument. Both preserve the integral and contract the first absolute moment. Reversibility gives $`PK_j=K_jP=K_{j+1}`$.

Put

```math
p=\frac{d^t}{2m},\qquad S=\mathbf{1}_{\{K_k\gt0\}},\qquad s=\int S,\qquad \delta=p-s.
```

A positive $`k`$-step probability is at least $`d^{-k}`$, while $`\pi(y)\le d/(2m)`$. Hence $`S\le pK_k`$ and $`\delta\ge0`$.

For two independent, uniformly random oriented edges $`xu,yv`$ (with replacement) let $`\gamma`$ be the probability that all four entries

```math
S(x,y),\quad S(u,y),\quad S(x,v),\quad S(u,v)
```

vanish. Under the diameter hypothesis $`\gamma=0`$. Indeed some endpoints are connected by a path of length at most $`k`$, allowing length zero even for a repeated edge. To get a walk of exactly $`k`$ steps one can first switch the starting endpoint and cross the first edge to adjust parity, then insert two-step excursions.

We will prove the following more general estimate **without** the diameter hypothesis, assuming only that $`p\ge1/3`$.

```math
\varepsilon+\gamma\ge4^{-k}/800,\qquad \varepsilon=(3p-1)/2.
```

For the diameter case we will first deduce $`p\ge1/3`$ as well. Set

```math
L=PS,\quad R=SP,\quad U=pK_{k+1},\quad a=(L+R)/2,\quad b=|L-R|/2.
```

Thus $`U\ge\max(L,R)=a+b`$ and $`0\le b\le1/2`$. Write $`T=\{S=1\}`$ and $`C=\{S=0\}`$.

Fix $`x`$ and an edge $`yv`$ with $`S(x,y)=S(x,v)=0`$. Let $`\theta`$ be the fraction of neighbors $`u`$ of $`x`$ with $`S(u,y)=S(u,v)=0`$. Then $`L(x,y)+L(x,v)\ge1-\theta`$. Choose $`x`$ with law $`\pi`$, independently choose $`y`$ with law $`\pi`$ and take one step from $`y`$ to $`v`$. Multiply this last inequality by the indicator of the two zeros and take expectations. The oriented edge $`yv`$ has the same law as $`vy`$, so both terms contribute equally. The mean of the indicator times $`\theta`$ is $`\gamma`$, giving

```math
-\gamma\le\int_C (1-R)(2L-1).
```

Interchanging the arguments exchanges $`L`$ and $`R`$. Averaging the two inequalities gives

```math
-\gamma\le\int_C (3a-1-2LR)
=\int_C\left(a-\frac12-2\left(a-\frac12\right)^2+2b^2\right).
```

Since $`2b^2\le b\le U-a`$, and $`\int U=p`$, it follows that

```math
\frac{\delta}{2}+\int_T U+2\int_C\left(a-\frac12\right)^2
\le \frac{3p-1}{2}+\gamma=:\eta. \tag{1}
```

In particular if $`\gamma=0`$ then $`p\ge1/3`$. We now assume $`0\le\varepsilon\le\eta\le1/1000`$, since the robust estimate is immediate for larger $`\eta`$. Put $`u=\sqrt{\eta}`$.

The crucial consequence of (1) is a mean square bound. On $`C`$, the integrals of $`(L-1/2)^2`$ and $`(R-1/2)^2`$ agree by symmetry. Their pointwise average equals $`(a-1/2)^2+b^2`$. Since $`\int b\le\int(U-a)=\delta`$, $`b^2\le b/2`$ and $`L^2\le U`$, we obtain

```math
\left\|L-\frac{1-S}{2}\right\|_2^2
\le\int_T U+\int_C(a-1/2)^2+\delta/2
\le\eta. \tag{2}
```

## 2. Correlations along a walk

Write $`F=3S-1`$, $`\lambda=-1/2`$, $`\rho=\lambda^k`$ and $`r=|\rho|`$. Then $`|F|\le2`$, the pointwise square satisfies $`F^2=F+2`$, and (2) reads $`\|PF-\lambda F\|_2\le3u`$. By stationarity and Jensen's inequality $`P`$ contracts the second norm. Summing a geometric series gives

```math
\|P^jF-\lambda^j F\|_2\le6u \qquad(j\ge0). \tag{3}
```

For a sharper scalar estimate let $`a_j=\langle F,P^jF\rangle`$. Direct expansion gives

```math
a_0=2+2\varepsilon-3\delta,\qquad
a_1=-1-4\varepsilon+6\delta+9\int_T L.
```

Thus $`|a_0-2|\le6\eta`$, $`|a_1+1|\le12\eta`$ and $`|a_1-\lambda a_0|\le9\eta`$, using $`\delta/2+\int_T L\le\eta`$. By self-adjointness and (3),

```math
|a_{j+1}-\lambda a_j|
=|\langle P^jF,PF-\lambda F\rangle|
\le 9\eta+6u\cdot3u=27\eta.
```

Iterating gives the useful uniform estimate

```math
|a_j-2\lambda^j|\le54\eta \qquad(j\ge0). \tag{4}
```

## 3. A positive semidefinite kernel

Define the row average $`\mu(x)=\sum_z\pi(z)F(x,z)`$, the Gram kernel $`Z`$ of the rows of $`F`$ and its pointwise square $`Q`$ by

```math
Z(x,y)=\sum_z\pi(z)F(x,z)F(y,z),\qquad Q(x,y)=Z(x,y)^2.
```

The kernel $`Q`$ is positive semidefinite since it is the Gram kernel of the tensor squares of those rows in $`L^2(\pi)`$. Write $`D=pK_k-S\ge0`$ and $`d_x=\sum_z\pi(z)D(x,z)`$. Then $`d_x\le p`$, $`\int d_x\,d\pi(x)=\delta`$ and $`\mu(x)=2\varepsilon-3d_x`$. Hence

```math
\|\mu\|_2^2\le4\eta^2+9p\delta\le 6.25\eta,\qquad
Z(x,x)=2+\mu(x)\le2+2\eta.
```

In particular $`|Z|\le2+2\eta`$ by Cauchy–Schwarz. Let $`DF`$ denote the kernel product integrating over the middle variable with law $`\pi`$. Applying weighted Cauchy–Schwarz to the sum over $`z`$ and then integrating gives

```math
\|DF\|_2^2\le\sum_{x,z}\pi(x)\pi(z)d_x D(x,z) Z(z,z)
\le p\delta(2+2\eta).
```

Since $`Z(x,y)=3p(P^kF)(x,y)-3(DF)(x,y)-\mu(y)`$, (3) implies

```math
\|Z-\rho F\|_2\le6u+4\eta+3\sqrt{p\delta(2+2\eta)}+2.5u\le13u. \tag{5}
```

For a stationary random walk $`X_0,X_1,\ldots`$ put

```math
M_j=\mathbb E Q(X_0,X_j)=\int K_j Q,\qquad
M_*=\int Q,\quad B=M_0,\quad A=M_1.
```

We estimate these moments as follows.

**Diagonal and edges.** We have $`B=\int (2+\mu)^2\,d\pi\le4+15\eta`$, since $`\mu\le2\eta`$. Also $`\int K_j Z=a_j`$ by expanding the sums. Thus Jensen's inequality gives $`A\ge a_1^2\ge1-24\eta`$.

**Independent vertices.** We have $`\int Z=\|\mu\|_2^2`$ and

```math
\int FZ=3p a_k-3\int DZ-\|\mu\|_2^2,
```

where $`DZ`$ inside this integral is pointwise multiplication. By (4) and $`|a_k|\le\|Z\|_\infty\le2+2\eta`$, the difference from $`2\rho`$ is at most

```math
54\eta+(2\eta+3\delta)(2+2\eta)+6.25\eta\le77\eta.
```

Expanding $`\int (Z-\rho F)^2\ge0`$ and using $`a_0\le2+2\eta`$ and $`r\le1/2`$ now yields

```math
M_*\ge 2\rho\int FZ-r^2 a_0\ge2r^2-78\eta. \tag{6}
```

**The two final times.** For $`j=k,k+1`$, put $`S_k=S`$, $`S_{k+1}=L`$. The kernel $`pK_j-S_j`$ is nonnegative with integral $`\delta`$, and $`0\le S_j\le1`$. Thus (5) and $`|Z-\rho F|\le4`$ give

```math
\int K_j(Z-\rho F)^2\le 3\cdot169\eta+16\delta/p\le603\eta.
```

Under $`K_k`$ the variable $`F`$ is always two. Under $`K_{k+1}`$ it is minus one except on $`T`$, whose probability is $`\int_T U/p\le3\eta`$. Hence

```math
\int K_k(Z-2\rho)^2\le603\eta,\qquad
\int K_{k+1}(Z+\rho)^2\le651\eta,
```

using $`|Z+\rho|\le4`$ on the exceptional set. Expand the squares and use (4) for the means of $`Z`$, which are within $`54\eta`$ of $`2\rho`$ and $`-\rho`$ respectively. As $`r\le1/2`$, this gives

```math
M_k\le4r^2+711\eta,\qquad M_{k+1}\le r^2+705\eta. \tag{7}
```

## 4. The even moment obstruction

Use a real orthonormal eigenbasis $`\phi_i`$ of $`P`$ in $`L^2(\pi)`$, with eigenvalues $`\lambda_i`$ and $`\phi_1=1`$. The spectral expansion of $`K_j`$ gives

```math
M_j=\sum_i w_i\lambda_i^j,\qquad
w_i=\sum_{x,y}\pi(x)\pi(y)Q(x,y)\phi_i(x)\phi_i(y)\ge0.
```

The sign follows from positive semidefiniteness. In particular $`w_1=M_*`$, $`\lambda_1=1`$, $`\sum_i w_i=B`$ and $`\sum_i w_i\lambda_i=A`$.

If $`k`$ is odd, $`M_{k+1}\ge M_*`$. By (6) and (7), $`r^2\le783\eta`$.

If $`k`$ is even then $`k\ge2`$. Put $`c=1/4`$, so $`c^k=r^2`$. The function $`x\mapsto x^k`$ is convex on the entire real line. Use its tangent at $`c`$ for all terms except the constant eigenfunction, where we keep the exact value one. This yields

```math
M_k\ge k c^{k-1}A-(k-1)c^k B+
\left[1-(1+3k)c^k\right]M_*.
```

For $`k\ge2`$, $`kc^{k-1}\le1/2`$, $`(k-1)c^k\le1/16`$ and the coefficient in brackets is between $`9/16`$ and one, by comparing consecutive terms. Substituting the bounds on $`A,B,M_*`$ gives

```math
M_k\ge 4r^2+\frac98 r^2-(12+15/16+78)\eta
\ge 4r^2+\frac98 r^2-91\eta.
```

Together with (7) this implies $`\tfrac98 r^2\le802\eta`$. In either parity $`\eta\ge r^2/800`$, as required. Finally, under the diameter hypothesis $`\gamma=0`$, so $`3p=1+2\varepsilon\ge1+4^{-k}/400`$. Substitution of $`p=d^t/(2m)`$ proves the theorem.

[Exact finite cross-checks](check_gap.py) exercise the deficit, the mean square estimate, the walk identities and both spectral inequalities on small graphs, including irregular examples. They do not test the hypothetical near-equality regime or replace the proof. Run `python3 -B check_gap.py` from this directory.
