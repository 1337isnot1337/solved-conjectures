# Removing the conditioning and resolving the coverage transition

Let $M$ be the maximum progression length in the sumset, $F$ the missing sums and $m=|F|$. Write $H=N\delta$ for its exact mean, and put

```math
 c_y=\log((N-1)y/2),\qquad
 T=\log\frac{N}{N-M}.
```

We consider $H=N^{o(1)}$ with $\log H=o(\log N)$. This implies $q\sim\sqrt{2\log N/N}$ by the formula for $\delta$. In particular the [total variation bound](OCCUPANCY.md) applies. Everywhere below we may prove statements about the joint experiment by sampling $m$ from $\mathop{\mathrm{Bin}}(N,\delta)$ and taking a uniform $m$-set of holes. The error in event probabilities is $o(1)$.

## 1. A growing number of holes

Suppose $H\to\infty$. For $m\ge2$ put $G_N=(m-1)T-c_m$ and put $G_N=0$ otherwise. Then

```math
 \left(\frac{m-H}{\sqrt H},\,G_N\right)
    \ \Longrightarrow\ (Z,G),
```

where $Z$ is standard normal, $G$ has distribution function $x\mapsto\exp(-e^{-x})$, and the two are independent.

Indeed in the comparison model the first assertion is the binomial central limit theorem, since $H\to\infty$ and $\delta\to0$. With high probability $H/2\le m\le2H$. In this range the conditional convergence from [Random holes](RANDOM-HOLES.md) is uniform at every fixed real argument, since any sequence of violating counts would contradict that theorem. Averaging the conditional probabilities on any half-line of the first coordinate proves joint convergence and independence.

The exact algebra on $m\ge2$ is

```math
 (H-1)T-c_H
 =\frac{H-1}{m-1}\left(G_N+\log(m/H)\right)
 +\frac{H-m}{m-1}c_H.
```

Write $a_N=c_H/\sqrt H$ and $Z_N=(m-H)/\sqrt H$. Thus

```math
 (H-1)T-c_H=G_N-a_N Z_N+o_{\Pr}(1+a_N).
```

We use the left side only on $m\ge2$, which has probability tending to one. There are three consequences.

* If $H/(\log N)^2\to\infty$, the limit is $G$.
* If $H/(\log N)^2\to h\in(0,\infty)$, the limit is $G-Z/\sqrt h$.
* If $H/(\log N)^2\to0$, division of the left side by $a_N$ gives the standard normal limit.

In the first range $T=O_{\Pr}(\log N/H)$, and $\kappa=-\log(1-\delta)=H/N+O(H^2/N^2)$. Hence

```math
 \kappa M-(H-1)T
 =O_{\Pr}\big(\log^2 N/H+H\log N/N\big)=o_{\Pr}(1).
```

Since $\kappa\to0$, the continuous Gumbel limit gives uniformly for integer thresholds $1\le k\le N$

```math
 \Pr(M\lt k)=\exp\left(-\tfrac12 N(N-1)\delta(1-\delta)^k\right)+o(1).
```

For example this follows by bracketing distribution functions at a finite grid of continuity points and then refining the grid, since one integer step changes the normalized variable by $o(1)$.

In all three ranges $T=(1+o_{\Pr}(1))c_H/H$ since $c_H\to\infty$ and $H\to\infty$. Therefore

```math
 M=(1+o_{\Pr}(1))N(1-\exp(-c_H/H)).
```

The substitution preserves relative error uniformly in the size of the exponent by monotonicity and concavity of $1-e^{-t}$ on $t\ge0$. In particular if $H\sim h\log N$ with fixed $h>0$, the limiting fraction is $1-e^{-1/h}$, as already obtained by [Talia](https://projectdiderot.com/papers/5d057251-728d-4e8b-924e-f2970a01c19d).

## 2. A bounded number of holes

If $H\to h\in(0,\infty)$, the number of holes tends to a Poisson variable of mean $h$. For each fixed $m$ the conditioning event has probability bounded below, so the conditional positions are asymptotically uniform in total variation. For $m=0,1,2$ the deficit $N-M$ is exactly $m$. For $m\ge3$ we give a limit distribution refining the known exponent.

Write $d=m-1$ and define a norm on $\mathbb R^d$ by

```math
 \|z\|_{\mathrm{span}}
 =\max(0,z_1,\ldots,z_d)-\min(0,z_1,\ldots,z_d).
```

Let $\Lambda$ be a Haar-random unimodular lattice in $\mathbb R^d$. Then conditional on this fixed count,

```math
 \frac{N-M-1}{N^{(d-1)/d}}
   \ \Longrightarrow
   \ \min_{0\ne z\in\Lambda}\|z\|_{\mathrm{span}} .
```

To prove this, order the uniform holes $x_0,\ldots,x_d$ randomly and put $v=(x_1-x_0,\ldots,x_d-x_0)$. The complement of a progression on the cyclic line is a progression in the same direction. Thus $N-M$ is the smallest interval length in slots that contains all the holes after a nonzero dilation and translation. Subtract the first hole's position on such an interval. The other positions, lifted to integers, are congruent to a common nonzero multiple of $v$. Conversely any such lifts give a covering interval of length one plus their span together with zero, provided the span is less than $N$. Such lifts exist by using residues in $[0,N-1]$. Consequently $N-M-1$ equals the shortest nonzero norm in the row lattice

```math
 \Lambda_v=\{z\in\mathbb Z^d:z\bmod N\in\mathbb F_N v\}.
```

Nonzero vectors in the zero residue class have norm at least $N$ and cannot affect this minimum.

The vector $v$ is uniform among vectors with distinct nonzero coordinates. Replacing it by a uniform nonzero vector costs $O_d(1/N)$ in total variation. Its line is then uniform among the $(N^d-1)/(N-1)$ lines, and $\Lambda_v$ has index $N^{d-1}$. The rescaled lattices are precisely the Hecke orbit of

```math
 a_N=N^{-(d-1)/d}\,\mathop{\mathrm{diag}}(1,N,\ldots,N)
```

in $\mathrm{SL}_d(\mathbb Z)\backslash\mathrm{SL}_d(\mathbb R)$. Here $a_N$ denotes the matrix in this paragraph only. Indeed right multiplication by integral determinant-one matrices moves the first coordinate line modulo $N$ to every line, by elementary row operations over the field lifted to integers. It preserves the full sublattice $N\mathbb Z^d$ before rescaling. Distinct lines give distinct lattices. The matrix commensurates the integral group since conjugation by its rational diagonal part in either direction sends the principal level-$`N`$ subgroup to integral matrices. The degree of the orbit tends to infinity.

Apply [Eskin and Oh, Theorem 1.2](https://arxiv.org/pdf/math/0409507#page=2) to this arithmetic lattice in the connected noncompact $\mathbb Q$-simple group $\mathrm{SL}_d(\mathbb R)$, with $d\ge2$. This gives Haar equidistribution. The shortest norm is continuous on the space of lattices, since in a neighbourhood of any fixed invertible basis only a finite set of integer coefficient vectors can attain the minimum. This proves the law. Tightness of the count and these fixed-count statements give $M/N\to1$ in probability whenever $H$ tends to a positive finite limit.

If $H\to0$, Markov's inequality alone gives $M=N$ with high probability, without any assumption on the rate of decay of $H$.
