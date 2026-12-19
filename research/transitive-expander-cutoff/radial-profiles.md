# Gaussian profiles and growing graph covers

[Peres's problem, ProofAtlas 461](README.md) · [Issue #2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446) · 14 December 2026 UTC

**Partial results.** Every limiting total variation profile of the rate-one
simple walk on regular expanders in a square-root time window is a
Gaussian convolution of a uniquely determined monotone tail. For covers
we give a rule for recovering the profile upstairs from the profile
downstairs, allowing both graphs to grow. At the tree mixing time, under
the relative spectral bound below, replace the random variable defining
the downstairs tail by its positive part, then convolve again. There is
also a transfer of cutoff under a weaker spectral bound.

The [tree comparison of Lubetzky and Peres](https://arxiv.org/abs/1507.04725)
and the [density argument of Golubev and Kamber](https://arxiv.org/abs/1905.11165)
are the starting points. See also
[Wentao Li's test at a single nonbacktracking length](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/main/problems/485).
Here the lower estimate uses a union over lengths, and the upper estimate
evolves a bounded-density part of their mixture for a short extra time.
This allows large point probabilities on the remaining part.

## A two-sided approximation for every start

Let $`G`$ be a finite connected simple $`d`$-regular graph on $`N`$
vertices, $`d\ge3`$, with gap of $`I-P`$ at least $`\gamma\gt0`$.
Write $`d_x(t)`$ for the continuous-time total variation distance
from $`x`$ to uniform. The graph may be bipartite.
For the discrete nonbacktracking walk starting at $`x`$, let
$`b_r`$ denote the vertex law after $`r`$ steps, and $`e_r`$ the
law of the last oriented edge, for $`r\ge1`$. For $`A\ge1`$ put
```math
 V_x(r,A)=\sum_y(b_r(y)-A/N)_+,\qquad
 E_x(r,A)=\sum_a(e_r(a)-A/(Nd))_+ .
```
Set $`E_x(0,A)=V_x(0,A)=(1-A/N)_+`$. The edge transition is doubly stochastic, so
$`E_x(r,A)`$ is nonincreasing in $`r`$ by convexity, with equality
between lengths zero and one by the uniform first step. We have
$`V_x(r,A)\le E_x(r,A)`$ by summing over edges with the same head.

Let $`R_t`$ be the distance from the root of the continuous-time simple
walk on the infinite $`d`$-regular tree. For $`U=V`$ or $`U=E`$,
$`t\ge1`$, and $`s\ge0`$,
```math
 \begin{aligned}
 \mathbb E U_x(R_t,A)
 &\le d_x(t)+\Pr(R_t\gt 2t)
       +\frac{d(2t+1)}{A},
 \\ d_x(t+s)&\le\mathbb E U_x(R_t,A)+\tfrac12\sqrt A\, e^{-\gamma s}.
 \end{aligned}
```

**Proof.** The tree walk projects to the walk on the graph by the
universal covering map. Given the radius, its position is uniform on
that sphere. Project the root-to-position geodesic to see that the
law on the graph is the mixture of the $`b_r`$ with weights
$`\Pr(R_t=r)`$.

For $`1\le r\le2t`$ take the heads of all oriented edges of mass
strictly greater than $`A/(Nd)`$. For length zero take the root
if $`A\lt N`$. Their union over these lengths has stationary mass
at most $`d(2t+1)/A`$. Its mass under the mixture is at least
the corresponding weighted sum of $`E_x(r,A)`$, proving the first
inequality.

For the upper bound retain $`\min(b_r(y),A/N)`$ at each vertex in
each component. The discarded mass of the mixture equals
$`\mathbb E V_x(R_t,A)`$. The retained submeasure has density of
squared norm at most $`A`$ relative to uniform. After time $`s`$,
spectral contraction bounds its distance from its mass times
uniform by $`\sqrt A\, e^{-\gamma s}/2`$. This proves the upper
bound for both choices.

In particular, for fixed $`d,\gamma`$, choosing $`A=t^2`$ and
$`s=2\log(t)/\gamma`$ for large $`t`$ gives
```math
 d_x(t)=\mathbb E U_x(R_t,t^2)+O_{d,\gamma}(\log(t)/\sqrt t).
 \tag{1}
```
Indeed $`R_t`$ is bounded by the Poisson jump count. Also
$`|d_x(t+s)-d_x(t)|\le s/(2\sqrt t)`$ by comparing Poisson laws
at the two times. Differentiate the mass function at time $`w`$ and
sum absolute values to get $`\mathbb E|J/w-1|\le1/\sqrt w`$ for
$`J`$ of mean $`w`$, then integrate. More generally the approximation
has error $`o(1)`$ if $`A/t\to\infty`$ and
$`\log A=o(\sqrt t)`$. The expectation of the nonnegative difference
$`E_x-V_x`$ is then $`o(1)`$, also after restricting to any set of radii.

## The square-root window

Take any sequence of these graphs of fixed degree and uniform positive
gap, any starting vertices and any sequence $`T\to\infty`$. One may
also average the distances over starting vertices with any prescribed
weights, kept fixed as time varies. This is the average of distances,
not the distance from a random initial law. Use the same averaging
on the clipped quantities. Set
```math
 v=(d-2)/d,\qquad t_z=T+z\sqrt T/v,\qquad
 f_N(u)=E_x\big(\max(0,\lfloor vT+u\sqrt T\rfloor),A\big)
```
with $`A/T\to\infty`$ and $`\log A=o(\sqrt T)`$. Along some
subsequence $`f_N`$ converges at all continuity points to a monotone
tail $`f(u)=\Pr(Y\gt u)`$ for $`Y`$ on the extended real line.
Here and below take the right-continuous version of a limiting tail.
Then for every fixed real $`z`$,
```math
 d_x(t_z)\longrightarrow
 \mathbb E f(z+Z)=\mathbb E\Phi(Y-z),
 \qquad Z\ \text{standard normal},
 \tag{2}
```
where $`\Phi`$ denotes the standard normal distribution function and
the normal variable is independent of $`Y`$.

Indeed, subsequential compactness follows by diagonal selection
on rational arguments and monotonicity. The tree radial walk couples to
a difference of two independent Poisson processes with rates
$`(d-1)/d`$ and $`1/d`$, changing inward steps at zero to outward
steps. There are almost surely only finitely many visits to zero
by positive drift. Thus $`(R_{t_z}-vT)/\sqrt T`$ converges in law
to $`z+Z`$. Since the limiting argument avoids the countably many
discontinuities of $`f`$, bounded convergence after quantile coupling
gives (2) by the approximation above.

The whole curve in (2) determines the law of $`Y`$ uniquely. Its limits
at the two ends determine the masses at infinity, and its negative
derivative is the convolution of the finite part of the law with the
standard normal density, whose Fourier transform never vanishes.
In particular when the distance profile converges, every subsequence
gives the same tail at continuity points.

## The relative spectral condition

Consider a graph covering $`G\to H`$ with $`N=|G|\to\infty`$ and
$`M=|H|`$ unrestricted. Assume the graphs are connected, simple and
$`d`$-regular, $`d\ge3`$ fixed, with a uniform positive gap on $`G`$
and hence also on $`H`$. Write $`q=d-1`$, $`L=\log N`$,
$`\ell=\log_q N`$ and $`T=\ell/v`$. For an adjacency eigenvalue
$`\lambda`$ put
```math
 \beta(\lambda)=
 \begin{cases}
 q^{-1/2} & |\lambda|\le2\sqrt q,
 \\ (|\lambda|+\sqrt{\lambda^2-4q})/(2q) & |\lambda|\gt2\sqrt q .
 \end{cases}
 \qquad
 S_N=\sum_{\lambda\ {\rm new}}\beta(\lambda)^{2\ell}.
```
Count with multiplicities only on the orthogonal complement of the
functions pulled back from $`H`$. No density condition is imposed
on the inherited spectrum. Even a new eigenvalue $`-d`$ is allowed.
Use bars to denote arithmetic means over starting vertices.

**Profile transfer.** Suppose $`\log(1+S_N)=o(\sqrt L)`$ and that
the downstairs average profile at $`t_z`$ converges for every real
$`z`$. Write it as $`\mathbb E\Phi(Y-z)`$ by (2). Then
```math
 \overline d_G(t_z)\longrightarrow\mathbb E\Phi(\max(0,Y)-z).
 \tag{3}
```
For transitive $`G`$ this is its worst-case distance. In particular,
if the downstairs profile is identically zero, the upstairs profile
is $`\Phi(-z)`$. When the base itself undergoes a transition here,
(3) specifies how the two transitions combine.

**Cutoff transfer.** The weaker condition $`\log(1+S_N)=o(L)`$
suffices for the following. If $`G`$ is transitive and $`H`$ has
worst-case cutoff at $`T_H`$, then $`G`$ has cutoff at
$`\max(T,T_H)`$. If $`H`$ has worst-case mixing time $`o(L)`$ at every
fixed precision, including when its size stays bounded, the conclusion
holds at $`T`$.

### Proof of both transfers

The vertex kernel of the nonbacktracking walk of length $`r`$ is a
polynomial $`B_r`$ in adjacency. Its eigenvalue $`b_r(\lambda)`$
satisfies
```math
 b_0=1,\quad b_1=\lambda/d,\quad q b_{r+1}=\lambda b_r-b_{r-1}
 \quad(r\ge1).
```
Indeed a uniform ordinary last step after a nonbacktracking path
backtracks with probability $`1/d`$, giving the previous length,
and otherwise extends the path uniformly. The two characteristic
roots have modulus at most $`\beta(\lambda)`$. If $`H_j`$ is
the sum of all degree $`j`$ monomials in the two roots, then
$`b_r=b_1 H_{r-1}-H_{r-2}/q`$ for $`r\ge2`$. This also holds at
a repeated root, hence
$`|b_r(\lambda)|\le C_d(r+1)\beta(\lambda)^r`$.

Let $`\Pi`$ average on each fiber. The row of $`B_r\Pi`$ is the
uniform lift of the downstairs row at the projected start, since
nonbacktracking paths lift uniquely. For $`\ell\le r\le C L`$
the sum of squares of all entries of $`B_r(I-\Pi)`$ is at most
$`C' L^2 S_N`$ by the spectral theorem. In one row, clipping the two
probability vectors at $`A/N`$ involves at most $`2N/A`$ coordinates
above threshold in either vector. Cauchy–Schwarz on their union,
then averaging over starts, gives
```math
 0\le\overline V_G(r,A)-\overline V_H(r,A)
 \le \sqrt{2C'L^2 S_N/A}.
 \tag{4}
```
The lower bound follows by convexity on each fiber and the lifted
excess equals the base excess with its own threshold $`A/M`$.

Take $`A=L^4(1+S_N)`$. Under the profile hypothesis,
$`\log A=o(\sqrt T)`$. For every fixed $`u\lt0`$ and
$`r\le\ell+u\sqrt T`$ the upstairs excess tends uniformly to one,
since there are at most $`C_d q^r`$ possible endpoints, so at most
$`C_d A q^r/N=o(1)`$ mass is retained below the cap. For
$`r\ge\ell`$ up to $`CL`$ the two excesses agree up to $`o(1)`$
by (4). Choose $`C`$ large enough to make larger radii negligible.
In the radial mixture the gap between $`\ell+u\sqrt T`$ and
$`\ell`$ has limiting probability tending to zero as $`u\uparrow0`$.
Use (1) with its variable threshold extension, replacing the base
vertex excess by the edge excess on the long radii. The limit is
$`\Pr(z+Z\lt0)+\mathbb E[{\bf1}_{z+Z\ge0} f(z+Z)]`$, which is (3).

Under the weaker cutoff hypothesis we only have $`\log A=o(L)`$.
Use $`s=(\log A)/\gamma=o(L)`$ in the finite upper bound. At any
$`t=\Theta(L)`$ above $`(1+\eta)T`$ for fixed $`\eta\gt0`$ the
radius lies between $`\ell`$ and $`CL`$ with probability tending to
one for suitable $`C`$. Apply (4) and then the downstairs finite
lower bound to obtain
```math
 \overline d_G(t+s)\le\overline d_H(t)+o(1).
```
Transitivity turns the left side into the worst-case distance.
The worst-case base distance is always a lower bound at the same
time by projection. Also at $`(1-\eta)T`$ the walk lies with high
probability inside a ball of radius $`(1-\eta/2)\ell`$, with
vanishing stationary mass. These bounds squeeze every fixed quantile
as claimed, since the base mixing times are $`O(L)`$ by the gap.

**Remaining scope.** The relative bound permits arbitrarily many old
outliers and includes covers with all new eigenvalues in the tree band.
For general transitive expanders we have neither this bound with a
known mixing base nor a proof that the nonbacktracking excess makes
a sharp transition on its full time scale. A Gaussian convolution
in a square-root window allows probability at both infinities and
does not prove cutoff. Written deductions, no independent review
or Lean verification.
