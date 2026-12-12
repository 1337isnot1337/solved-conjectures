# Boundary regularity and integer multipliers

Research supplement to the [existing candidate](CANDIDATE_PROOF.md) for
[Pereira–Plosker, Conjecture 1, p. 7](https://arxiv.org/pdf/1405.2845#page=7)
([issue 96](https://github.com/1337isnot1337/solved-conjectures/issues/96)).
The example below has a continuous complex derivative up to the closed
half-plane, strengthening the real right-derivative example in Section 8.
It does not address a requirement of holomorphic extension across the
boundary. The [source and priority questions](NOVELTY.md) remain open.
This note has no independent review or Lean verification.

## An elementary necessity estimate

Use the causal density $`h`$ of Section 2 of the candidate. More generally,
let $`h`$ vanish on the negative half-line, be locally absolutely continuous
on the line and have integrable derivative. Suppose $`F=h*\nu`$ is integrable
for a nonzero finite positive measure $`\nu`$ supported on the nonnegative
half-line. Then $`h`$ is integrable.

Indeed, choose $`R`$ so that $`m=\nu([0,R])`$ exceeds the remaining mass
$`b=\nu((R,\infty))`$. Write $`H(T)=\int_0^T |h(t)| dt`$. For delays
$`0\le u\le R`$, integrating the derivative gives
$`\int_0^T |h(t)-h(t-u)| dt\le R\|h'\|_1`$.
For longer delays the integral of $`|h(t-u)|`$ is at most $`H(T)`$.
Subtract the short-delay convolution from $`mh`$ and use the triangle
inequality to obtain

```math
(m-b)H(T)\le \|F\|_1+mR\|h'\|_1.
```

This uniform bound suffices in place of the Fourier inversion step after
equation (13) of the candidate. There, positivity of $`F`$ and the finite
boundary derivative give integrability of $`F`$ by monotone convergence.

## A counterexample with continuous boundary derivative

For $`k\ge1`$ put $`N=4^k`$, $`q_k=2^{-\lceil\log_2 k\rceil}`$ and
$`S_N(w)=1+w+\cdots+w^{N-1}`$. Define

```math
P_N(w)=N^{-2}w^N(1-w^N)^2S_N(w),\qquad
C(w)=1-w+\sum_{k\ge1}q_kP_{4^k}(w)=\sum_{n\ge0}c_nw^n.
```

Each block has coefficient norm $`4/N`$, so the coefficients are absolutely
summable. Clearly $`C(1)=0`$ and $`C(w)>0`$ for $`0\le w\lt1`$.

The derivative series converges uniformly on the closed disk. In fact,
writing $`x=|1-w|`$, for $`x>0`$ and $`|w|\le1`$ we have

```math
|P_N'(w)|\le K\min\{Nx,(Nx)^{-1}\}
```

with an absolute constant $`K`$. For $`Nx\le1`$, use the double zero at one,
degree below $`4N`$ and coefficient norm $`4/N`$ to bound the second derivative
by $`64N`$ and integrate along the segment from one. For $`Nx\ge1`$,
differentiate $`w^N(1-w^N)^3/(N^2(1-w))`$. The two resulting bounds are
$`O(1/(Nx))`$ and $`O(1/(Nx)^2)`$. Splitting at $`4^kx=1`$ gives two geometric
sums bounded independently of $`x`$. The derivative tail starting at block
$`j`$ is therefore uniformly $`O(q_j)`$, including at one where each block
derivative vanishes. Integration along segments now gives the relative
complex derivative on the boundary, with $`C'(1)=-1`$.

Set $`w=2^{-(s-1)}`$ and $`\zeta(s)=2^{-s}C(w)`$. This Dirichlet series
converges absolutely for $`\mathop{\mathrm{Re}}s\ge1`$, is positive for real
$`s>1`$ and has derivative $`(\log 2)/2`$ at one, continuous from the entire
closed half-plane. Its coefficients at exponents $`(n+1)\log 2`$ are
integers $`2^nc_n`$. Indeed a block begins at $`n=N`$ and its denominator
divides $`2^{4k+\lceil\log_2 k\rceil}`$, with exponent at most $`4^k`$.

Nevertheless no multiplier as in the conjecture exists. The cumulative
coefficients $`a_n=\sum_{i=0}^n c_i`$ are the coefficients of

```math
\frac{C(w)}{1-w}
=1+\sum_{k\ge1}\frac{q_k}{N^2}w^N(1-w^N)S_N(w)^2,
\qquad N=4^k.
```

The block supports lie in disjoint intervals $`[N,4N-2]`$. The first $`N`$
coefficients of each block contribute $`q_kN(N+1)/(2N^2)`$ to the absolute
sum. Since $`q_k\ge1/(2k)`$, the cumulative sequence is not summable.
After removing the initial delay and constant factor, take
$`\mu=\sum c_n\delta_{n\log 2}`$ as in the candidate. Then $`h+h'=a_n`$
almost everywhere on each interval from $`n\log 2`$ to $`(n+1)\log 2`$.
The derivative is integrable, so $`h`$ is not. By the Laplace conversion
of Section 7 any admissible multiplier would yield a nonnegative
convolution with finite integral, contradicting the estimate above.

## Integer multiplicities in the positive case

In Section 4.2 of the candidate, the grid cumulative series $`A`$ belongs
to the real convolution algebra of summable sequences and is strictly
positive on $`[0,1]`$. Choose $`0\lt\varepsilon\lt\min A`$ on that interval.
Apply the Section 3 lemma to $`A-\varepsilon`$ to get a nonnegative summable
$`B`$ with $`B_0>0`$ and $`AB\ge\varepsilon B`$ coefficientwise.

For the mesh $`\delta`$, let $`r_n=e^{-n\delta}`$, $`D=r+|A|*r`$, where
$`|A|`$ takes absolute values coefficientwise. Choose $`L\varepsilon B_0\ge1`$
and set $`U=L B*D`$. Round each $`U_n`$ up to a multiple $`V_n`$ of $`r_n`$.
All entries are positive, the error is bounded by $`r`$ and $`V`$ is summable.
Coefficientwise,

```math
A*V\ge L\varepsilon B_0 D-|A|*r\ge0.
```

Thus $`V`$ can replace the multiplier weights in (12) and (16).
The resulting positive Dirichlet coefficients $`V_ne^{n\delta}`$ are integers,
so they can be realized by repeating each catalyst entry that many times.
This refinement requires the integrability hypothesis of the positive
construction. It does not remove the obstruction above.
