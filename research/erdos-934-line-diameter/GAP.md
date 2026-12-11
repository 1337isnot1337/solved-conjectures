# A strict improvement on the three-halves coefficient

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Erdős #934](https://www.erdosproblems.com/934) · [Limit theorem](README.md) · [Sources](SOURCES.md)

**Research note, 11 December 2026.** Written argument, without independent review or formal verification. This concerns the number of **all** edges of a graph satisfying the line diameter condition. The upper bound here does not address the more general marked-edge problem.

**Theorem.** Let $`t\ge2`$ be an integer, let $`k=t-1`$, and let $`G`$ be a finite simple graph of maximum degree at most $`d`$ with $`m\gt0`$ edges. If the diameter of its line graph is at most $`t`$, then

```math
m\le\frac{3d^t}{2(1+16^{-k}/45000)}.
```

In particular each fixed diameter admits an upper coefficient strictly smaller than $`3/2`$. The saving is small and depends on the diameter. For comparison, [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang, Theorem 6](https://arxiv.org/pdf/2103.11898#page=3) have an upper bound with coefficient $`3/2`$ and lower-order savings. Their estimate can be better at finite degrees. At diameter two much stronger bounds are known. This theorem leaves the proposed sharp bounds at diameters three and above unsettled.

The proof first shows that near equality forces the support of a walk kernel, after centering, to be nearly an eigenfunction with eigenvalue $`-1/2`$. Then the squared correlations of its rows give a second kernel with nonnegative spectral weights. The constant eigenfunction alone forces more mass in an even moment than near equality allows.

## 1. The support and a deficit inequality

Discard isolated vertices. Let $`P`$ be simple random walk on $`G`$ with stationary probability $`\pi(x)=\deg(x)/(2m)`$. Kernels are functions on vertex pairs. Write $`\int`$ and $`\|\cdot\|_1`$ for integration and the absolute first moment under $`\pi\otimes\pi`$, using just $`\pi`$ for functions of one variable. The symmetric transition densities are

```math
K_j(x,y)=\frac{P^j(x,y)}{\pi(y)} \qquad (j\ge0).
```

Write $`PH`$ for averaging a kernel $`H`$ over a random step from its first argument, and $`HP`$ for the same operation on its second argument. Both preserve the integral and contract the first absolute moment. Reversibility gives $`PK_j=K_jP=K_{j+1}`$.

Put

```math
p=\frac{d^t}{2m},\qquad S=\mathbf{1}_{\{K_k\gt0\}},\qquad s=\int S,\qquad \delta=p-s.
```

A positive $`k`$-step probability is at least $`d^{-k}`$, while $`\pi(y)\le d/(2m)`$. Hence $`S\le pK_k`$ and $`\delta\ge0`$.

For every two edges $`xu,yv`$, at least one of

```math
S(x,y),\quad S(u,y),\quad S(x,v),\quad S(u,v)
```

is one. Indeed some endpoints are connected by a path of length at most $`k`$, allowing length zero even for a repeated edge. To get a walk of exactly $`k`$ steps one can first switch the starting endpoint and cross the first edge to adjust parity, then insert two-step excursions.

Set

```math
L=PS,\quad R=SP,\quad U=pK_{k+1},\quad a=(L+R)/2,\quad b=|L-R|/2.
```

Thus $`U\ge\max(L,R)=a+b`$ and $`0\le b\le1/2`$. Write $`T=\{S=1\}`$ and $`C=\{S=0\}`$.

Fix $`x`$ and an edge $`yv`$ with $`S(x,y)=S(x,v)=0`$. Every neighbor $`u`$ of $`x`$ satisfies $`S(u,y)+S(u,v)\ge1`$, so $`L(x,y)+L(x,v)\ge1`$. Choose $`x`$ with law $`\pi`$, independently choose $`y`$ with law $`\pi`$ and take one step from $`y`$ to $`v`$. Multiply this last inequality by the indicator of the two zeros and take expectations. The oriented edge $`yv`$ has the same law as $`vy`$, so both terms contribute equally. This gives

```math
0\le\int_C (1-R)(2L-1).
```

Interchanging the arguments exchanges $`L`$ and $`R`$. Averaging the two inequalities gives

```math
0\le\int_C (3a-1-2LR)
=\int_C\left(a-\frac12-2\left(a-\frac12\right)^2+2b^2\right).
```

Since $`2b^2\le b\le U-a`$, and $`\int U=p`$, it follows that

```math
\frac{\delta}{2}+\int_T U+2\int_C\left(a-\frac12\right)^2
\le \frac{3p-1}{2}=:\varepsilon. \tag{1}
```

In particular $`p\ge1/3`$. We will show $`\sqrt{\varepsilon}\ge 4^{-k}/300`$. In what follows write $`u=\sqrt{\varepsilon}`$ and assume $`u\le1/10`$, since otherwise the claim is immediate.

## 2. An approximate eigenfunction and its row correlations

Pointwise domination and (1) give

```math
\|3S-K_k\|_1\le3\delta+|3p-1|\le8\varepsilon.
\tag{2}
```

Also $`\int b\le\int(U-a)=\delta`$. Using Cauchy–Schwarz on $`C`$ gives

```math
\left\|L-\frac{1-S}{2}\right\|_1
\le\int_T U+\int b+\frac{u}{\sqrt{2}}
\le3\varepsilon+\frac{u}{\sqrt{2}}.
```

Define $`F=3S-1`$ and $`\mu(x)=\sum_z\pi(z)F(x,z)`$. Then $`|F|\le2`$ and the pointwise square satisfies $`F^2=F+2`$. Each row of $`K_k`$ integrates to one. Thus

```math
\|\mu\|_1\le8\varepsilon,\qquad
\|PF+F/2\|_1\le9\varepsilon+3u/\sqrt{2}\le4u. \tag{3}
```

Define the Gram kernel of the rows and the scalar $`\rho`$ by

```math
Z(x,y)=\sum_z\pi(z)F(x,z)F(y,z),\qquad \rho=(-1/2)^k.
```

Replace the first factor in this sum by $`K_k(x,z)-1`$. By (2) the cost in first absolute moment is at most $`16\varepsilon`$. The new sum is $`P^k F(x,y)-\mu(y)`$, so $`\|Z-P^kF\|_1\le24\varepsilon`$. Iterating (3) by contraction and summing a geometric series gives

```math
\|Z-\rho F\|_1\le24\varepsilon+8u\le11u.
```

Set $`c=1/4`$ and let $`Q(x,y)=Z(x,y)^2`$, again a pointwise square. This is a positive semidefinite kernel, since it is the Gram kernel of the tensor squares of the rows of $`F`$ in $`L^2(\pi)`$. As $`|Z|\le4`$ and $`|\rho F|\le1`$,

```math
\|Q-c^kF^2\|_1\le55u. \tag{4}
```

## 3. Five moment estimates

For a stationary walk $`X_0,X_1,\ldots`$ write

```math
M_j=\mathbb E Q(X_0,X_j)=\int K_j Q,\qquad
M_*=\int Q,\qquad B=M_0,\qquad A=M_1.
```

We will use the following bounds.

* **Diagonal.** Since $`Z(x,x)=2+\mu(x)`$ and $`|\mu|\le2`$, one has $`B\le4+6\|\mu\|_1\le4+48\varepsilon`$.
* **Adjacent vertices.** The mean of $`Z(X_0,X_1)`$ is $`\int F(PF)`$. By (3) this differs from $`-\tfrac12\int F^2`$ by at most $`8u`$, and the latter differs from $`-1`$ by at most $`4\varepsilon`$. Squaring the mean gives $`A\ge1-18u`$ by Jensen's inequality.
* **Independent vertices.** By (4) and $`\int F^2\ge2-8\varepsilon`$, one has $`M_*\ge2c^k-56u`$.
* **After $`k`$ or $`k+1`$ steps.** By (2) and contraction, $`K_k,K_{k+1}`$ are within $`8\varepsilon`$ in first absolute moment of $`3S,3L`$ respectively. These comparison kernels are bounded by three. Since $`|Q-c^kF^2|\le16`$, (4) implies for either $`j=k`$ or $`j=k+1`$ that

```math
\left|M_j-c^k\int K_jF^2\right|\le165u+128\varepsilon\le178u.
```

On the support of $`K_k`$ we have $`F^2=4`$. Also $`F^2=1+3S`$ everywhere and $`\int K_{k+1}S=\int_T U/p\le3\varepsilon`$. Consequently

```math
M_k\le4c^k+180u,\qquad M_{k+1}\le c^k+181u. \tag{5}
```

## 4. The even moment obstruction

Use a real orthonormal eigenbasis $`\phi_i`$ of $`P`$ in $`L^2(\pi)`$, with eigenvalues $`\lambda_i`$ and $`\phi_1=1`$. The spectral expansion of $`K_j`$ gives

```math
M_j=\sum_i w_i\lambda_i^j,\qquad
w_i=\sum_{x,y}\pi(x)\pi(y)Q(x,y)\phi_i(x)\phi_i(y)\ge0.
```

The sign follows from positive semidefiniteness. In particular $`w_1=M_*`$, $`\lambda_1=1`$, $`\sum_i w_i=B`$ and $`\sum_i w_i\lambda_i=A`$.

If $`k`$ is odd then $`M_{k+1}\ge M_*`$. By (5) this implies $`c^k\le237u`$.

If $`k`$ is even, then $`k\ge2`$ and the function $`x\mapsto x^k`$ is convex on the entire real line. Use its tangent at $`c`$ for all terms except the constant eigenfunction, where we keep the exact value one. This yields

```math
M_k\ge k c^{k-1}A-(k-1)c^k B+
\left[1-(1+3k)c^k\right]M_*.
```

For all $`k\ge2`$, $`kc^{k-1}\le1/2`$, $`(k-1)c^k\le1/16`$ and the coefficient in brackets is between $`9/16`$ and one, by direct comparison of consecutive terms. Substituting the preceding bounds therefore gives

```math
M_k\ge4c^k+\frac98c^k-9u-3\varepsilon-56u
\ge 4c^k+\frac98c^k-66u.
```

Together with (5) this implies $`\tfrac98c^k\le246u`$. In either parity $`u\ge c^k/300`$, as required. Finally $`3p=1+2u^2\ge1+16^{-k}/45000`$. Substitution of $`p=d^t/(2m)`$ proves the theorem.

[Exact finite cross-checks](check_gap.py) exercise (1), (2), the adjacent-vertex identity and both spectral inequalities on small graphs, including irregular examples. They do not test the hypothetical near-equality regime or replace the proof. Run `python3 -B check_gap.py` from this directory.
