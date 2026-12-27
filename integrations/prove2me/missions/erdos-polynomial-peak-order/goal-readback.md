# Sharp bounds for polynomial values under a root count condition

For every pair of real numbers $`t_1>0`$ and $`d>0`$, there exist real constants $`c>0`$, $`C>0`$ and $`R_0>t_1`$ such that **both bounds below hold for every real** $`R\ge R_0`$.

## Definitions

For $`P\in\mathbb C[X]`$, write

```math
M(P)=\sup_{x\in[-1,1]}|P(x)|,
```

where $`x`$ is real and the absolute value is the complex modulus. For $`R>0`$, put

```math
S(d,R)=
\begin{cases}
1, & 0\lt d<1,
\\ \displaystyle\frac{1}{\sqrt R}
\exp\!\left(-\frac{2dR}{\pi}
\log\!\left(\frac{\cos(\pi/(4d))}{\sin(\pi/(4d))}\right)\right),
& d\ge1.
\end{cases}
```

The logarithm is natural. In particular, $`S(1,R)=1/\sqrt R`$.

For a positive integer $`n`$ and real $`\theta,t`$, define

```math
a=\cos(\theta-t/n),\qquad b=\cos(\theta+t/n),\qquad
I_n(\theta,t)=[\min\{a,b\},\max\{a,b\}].
```

For nonzero $`P`$, let $`N_P(n,\theta,t)`$ be the sum of the multiplicities of the distinct roots $`z\in\mathbb C`$ of $`P`$ with $`\mathop{\mathrm{Im}}z=0`$ and $`\mathop{\mathrm{Re}}z\in I_n(\theta,t)`$. The empty sum is zero. Both endpoints count in either order, and a root at coincident endpoints contributes its multiplicity once. The window uses $`n`$ even when the degree is smaller.

The **count condition** at $`(P,n,\theta)`$ is

```math
N_P(n,\theta,t)>\frac{2dt}{\pi}
\qquad\text{for every real }t\text{ satisfying }t_1\lt t\lt R.
```

Neither $`t_1`$ nor $`R`$ is tested.

## Upper bound

For every positive integer $`n`$, every nonzero $`P\in\mathbb C[X]`$ of degree at most $`n`$, and every real $`0<\theta<\pi`$, the count condition at $`(P,n,\theta)`$ implies

```math
|P(\cos\theta)|\le C\,S(d,R)\,M(P).
```

There is no further lower bound on $`n`$ in this implication.

## Lower bound

For every nonnegative integer $`n`$ satisfying $`R\sqrt R\le n`$, there exists a monic polynomial $`P\in\mathbb C[X]`$ of degree exactly $`n`$ whose roots are all simple, real and strictly between $`-1`$ and $`1`$. This same polynomial satisfies the count condition at $`(P,n,\pi/2)`$ and

```math
c\,S(d,R)\,M(P)\le |P(0)|.
```

Equality in the threshold $`R\sqrt R\le n`$ is allowed. The threshold forces $`n>0`$ since $`R\ge R_0>t_1>0`$. The polynomial may depend on $`R`$ and $`n`$, while $`c,C,R_0`$ are fixed once $`t_1,d`$ are given.
