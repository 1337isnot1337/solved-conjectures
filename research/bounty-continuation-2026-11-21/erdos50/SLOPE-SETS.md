# A packing bound for positive finite slopes of the totient distribution

**Partial theorem toward [Erdős 50](https://www.erdosproblems.com/50).**
Let $f$ be the limiting distribution function of $`\varphi(n)/n`$ on
$`[0,1]`$. There is an absolute $`\kappa>4/3`$ such that the set

```math
 \{x\in(0,1):0\lt f'(x)\lt\infty\}
```

has **zero packing measure** for the gauge
$`g(r)=r(\log(1/r))^\kappa`$ at small $r$, and hence zero Hausdorff
measure for the same gauge. The exponent $`4/3`$ itself works as well.
The estimate below applies even to slopes that stay in a sufficiently
small relative range without converging. It does not prove that the set
is empty. [Sources, scope and checks](SLOPE-AUDIT.md).

The proof uses two different consequences of a local slope bound.
A small interval carrying bounded density restricts the probability
of every individual choice of prime divisors. This puts a lower bound
on their total log product at each earlier scale. Near-linearity also
fixes the joint law of the most recent selections by the earlier
[prime-band argument](PRIME-BANDS.md). Subtracting the part of a
quadratic function forced by those selections gives a strict decrease
in the average over a shrinking neighborhood.

## 1. Finite range theorem

Use the independent variables $`B_p`$ of means $`1/p`$ taking values
zero and one. Put

```math
 b(p)=\log\frac p{p-1},\qquad
 Y=\sum_p b(p)B_p,\qquad
 Y_t=\sum_{p\le e^t} b(p)B_p,\qquad
 S_t=\sum_{p\le e^t}(\log p)B_p.
```

Here the cutoff parameter is the **logarithm** of the largest prime
allowed. The series converges almost surely by its finite expectation.
The law of $`e^{-Y}`$ gives Schoenberg's distribution. Let $G$ be the
cumulative function of $Y$, and write $`E_r=\{z:\mathrm{dist}(z,E)\le r\}`$.
Use $`|E_r|`$ for its Lebesgue measure. Fix

```math
 0\lt d_0\le d_1\lt\infty,\qquad 0\lt r_0\lt 1.
```

Let $T$ be large and $E$ a nonempty compact set. Suppose that for each
$`y\in E`$ there is $`d_y\in[d_0,d_1]`$ such that

```math
 |G(y+s)-G(y)-d_y s|\le\varepsilon |s|
 \qquad(e^{-T}\le |s|\le r_0).
 \tag{1}
```

**Theorem.** There are absolute constants $`\kappa>4/3`$ and $`q>1`$.
Choose $`\varepsilon>0`$ sufficiently small depending on the slope range
alone, then $`t_0`$ sufficiently large depending also on $`r_0`$. Put $`t_j=t_0 q^j`$ for
integers $`j\ge0`$, and $`R_t=t^2 e^{-t}`$. Then

```math
 \sum_{t_j\le T} t_j^\kappa |E_{R_{t_j}}| \ll 1,
 \qquad
 |E_{e^{-T}}| \ll T^{-\kappa}.
 \tag{2}
```

Here $`t_0`$ is chosen once. The bounds are uniform in $T$ and $E$.
The second estimate follows from the last term of the first when
$`T\ge t_0`$. Thus the number of $`e^{-T}`$-separated points satisfying
(1) is $`O(e^T/T^\kappa)`$ by taking $E$ to be any finite collection
of them.

Write

```math
 A_t=\{Y_t\in E_{R_t}\},\quad p_t=\Pr(A_t),\quad
 a=7/10,\quad
 \Pi_t=\sum_{e^{at}\lt p\le e^t} B_p\,\delta_{(\log p)/t}.
```

A point of $`\Pi_t`$ records a selected prime by its normalized log.
The two main facts will be a Poisson law conditional on $`A_t`$ and
a deterministic lower bound on $`S_t`$ along the same paths.

## 2. Uniformity of the prime law

We use a sequential convention. In this section and below $`o(1)`$
means convergence along **every** sequence with $`t\to\infty`$,
$`T\ge t`$ and $`\varepsilon\to0`$ in (1), keeping the slope range
fixed. Allow $`r_0`$ to vary subject to $`r_0\ge e^{-t/2}`$. Once
$`r_0`$ is given we can enforce this by increasing $`t_0`$. In particular any fixed strict inequality obtained in this
limit holds uniformly for all sufficiently large $t$ and sufficiently
small $`\varepsilon`$. The sets and slopes may vary with the sequence.

We have

```math
 p_t\asymp |E_{R_t}|,\qquad
 (\Pi_t\mid A_t)\ \Longrightarrow\ \Pi,
 \tag{3}
```

where $`\Pi`$ is the Poisson point process on $`[a,1]`$ with intensity
$`du/u`$. The total number of points has bounded moments of every fixed
order under the conditioning. We include details to justify this use
of a limit at moving centers and at the smallest allowed scale.

For $`y\in E`$ and any scale $`s`$ with
$`R_t\le s\le e^{-at}`$, the measures
$`s^{-1}\Pr((Y-y)/s\in\cdot)`$ differ from $`d_y`$ times Lebesgue
measure by $`o(1)`$ on intervals inside any fixed compact set,
uniformly in their endpoints. Every fixed multiple of such a scale is
eventually below $`r_0`$. Indeed (1) controls the two increments
from $y$, and displacements below $`e^{-T}`$ cost $`O(e^{-T}/s)=o(1)`$
by monotonicity. The interval comparison also applies to uniformly
bounded tests of uniformly bounded variation by integration by parts.

Take $`h=R_t`$. For a bounded interval $I$ in a fixed compact set of
rescaled coordinates, with length bounded below, first condition on
$`Y\in y+hI`$. For primes in $`[e^{at},1/h]`$ the joint factorial
moment calculation in [sections 1–2 of the earlier note](PRIME-BANDS.md)
applies uniformly. Here is how to use it.

* The prime average on a dyadic interval starting at $P$ uses the
  distribution at scale $`1/P\ge h`$, just controlled, and prime counts
  at length $`P^2h\ge P^{2-1/a}`$. The strict inequality
  $`2-1/a=4/7>17/30`$ permits the same
  [Guth–Maynard estimate, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2).
  All shifts of the other primes in the tuple are $`O_k(1/P)`$ when
  this is the least dyadic interval of a tuple of length $k$.
  Thus the error in the earlier formula (3) remains $`o(h/\log P)`$.
* Summing the interval estimates, discarding coincidences and omitting
  the prescribed primes from $Y$ as in the earlier formula (4) gives
  the independent Poisson factorial moments for counts on any fixed
  disjoint subintervals of $`[a,1]`$ in the coordinate $`(\log p)/t`$.
  For a range ending at one, first stop at $`1/h`$. Its normalized log
  endpoint tends to one. Mertens' estimate gives the claimed means.
  Smooth upper and lower tests for $I$ suffice, uniformly by
  approximating the two endpoints on a fixed fine mesh.
* For the omitted range $`1/h\lt p\le e^t`$, the sum of reciprocal
  primes is $`o(1)`$. The probability of a prescribed selection of
  $k$ distinct primes in that range and the window condition is
  $`O_k(h/\prod p)`$. Their displacement is $`O_k(h)`$, and the
  law omitting them is dominated by the full law divided by their
  vacancy probability. Hence every positive moment of this last count
  tends to zero under the conditioning.

This proves the assertion for the full variable, using the method of
moments. To transfer it to $`Y_t`$, the independent tail
$`Z=Y-Y_t`$ has mean $`O(e^{-t})=o(h)`$. For $`h\le r\le r_0/2`$ the prefix
has mass $`O(r)`$ within distance $r$ of $y$, by intersecting with
$`Z\le h`$ and applying (1).
For a fixed compactly supported Lipschitz test at scale $h$, the
conditional change in expectation given $`Z=z\le r_0/4`$ is
$`O((h+z)\min(1,z/h))=O(z)`$. For larger tails we have
$`\Pr(Z>r_0/4)\ll\exp(-e^t r_0/4)=o(h)`$ by Markov applied to
$`\exp(e^t Z)`$. Its expectation is bounded by independence,
$`e^t b(p)\le2`$ for these primes and $`\sum_{p>e^t}e^t/p^2\ll1`$.
Averaging and approximating intervals
gives the same window mass $`h(d_y|I|+o(1))`$ for $`Y_t`$.

For any event of the prime counts, its joint probability with the
prefix window times $`\Pr(Z\le\eta h)`$ is at most the corresponding
full probability with $I$ enlarged by $`\eta`$ at each end.
Use the same bound for the complement and let $`\eta\downarrow0`$.
This transfers convergence of the conditional probabilities, and
the upper bound with a fixed enlargement transfers the moment bounds.
Convergence on intervals with a tight total count gives convergence
of the finite point processes. For example one may approximate
continuous functions of the positions by a finite partition and
then bound the tail of the count by its moments.

Each component of $`E_h`$ has length at least $`2h`$, so it can be
partitioned into intervals of lengths between $h$ and $`2h`$ with
centers at distance at most $h$ from $E$. Assign endpoints to just
one part. The comparison applies with any endpoint convention by
the same smooth bounds. Summing the window estimates proves (3).
In particular $`p_t\gg R_t`$ whenever (1) holds in this regime.

## 3. A lower bound from the first recent selection

For a finite point configuration $`\pi`$ in $`[a,1]`$ define

```math
 v(\pi)=
 \begin{cases}
 0 & \pi=\varnothing,\\  \displaystyle\sum_{u\in\pi}u+\min\pi-1 & \pi\ne\varnothing.
 \end{cases}
 \qquad V_t=v(\Pi_t),\qquad X_t=S_t/t-1+5(\log t)/t .
```

The function $v$ is nonnegative, since $`2a>1`$, and at most the
count. Put $`K_t=\sum_{p\le e^t}B_p`$. On $`A_t`$ with $`K_t\le t^2`$,
for all sufficiently large $t$ we have

```math
 X_t\ge V_t.
 \tag{4}
```

Indeed for $`at\le u\le t`$ the sum $`Y_{u-}`$ over primes strictly
below $`e^u`$ is within $`O(t^2e^{-u})`$ of $E$, since removing one
of the later primes costs at most $`2e^{-u}`$. The probability of that
specific pattern of primes below $`e^u`$ is

```math
 \prod_{p\lt e^u}(1-1/p)
 \prod_{\substack{p\lt e^u\\ B_p=1}}\frac1{p-1}
 \gg e^{-S_{u-}}/u
```

by Mertens' theorem. Independently the omitted tail is
$`O(e^{-u})`$ with probability at least one half by its expectation.
Since $`t^2e^{-at}=o(r_0)`$, by (1) the joint probability is $`O(t^2e^{-u})`$. Hence
$`S_{u-}\ge u-3\log t-O(1)`$. The same bound holds with the endpoint
included. Use it just before the first selection in $`(at,t]`$ in
log coordinates, then add **all** recent selected logs. If there is
no selection use it at $t$. This proves (4).

We will also use (4) when passing from $t$ to $`s=qt`$ with
$`1\lt q\lt1/a`$. Write $`\delta=q-1`$ and $`J=K_s-K_t`$.
On $`A_t`$ with $`K_s\le t^2`$, the following alternatives hold.

1. If the first selection of $`\Pi_s`$ is at a log at most $t$, then
   $`X_s\ge V_s`$. The preceding argument up to that selection uses
   $`A_t`$ since its log is at least $`as\ge at`$.
2. Otherwise $`V_s\le J`$ and $`X_s\ge V_s-\delta`$. Apply the
   bound at $t$ and add the new logs. When $`J>0`$, replacing the first
   new log by $t$ in the minimum term loses at most $`(s-t)/s`$.
   For $`J=0`$ the same loss suffices.

The events ignored here have negligible effect. In detail
$`\mathbf E\,2^{K_s}\ll s`$ by Mertens' theorem, so the contribution of
$`K_s>t^2`$ to any fixed polynomial moment of $`K_s`$ is
$`O(e^{-ct^2})`$ for some $`c>0`$. This also handles $`X_s,V_s`$,
which are bounded in absolute value by $`O(1+K_s)`$.
Moreover

```math
 \Pr(A_s\setminus A_t)\ll e^{-ct^2}.
 \tag{5}
```

Indeed entry would require $`Y_s-Y_t\ge R_t-R_s\ge R_t/2`$ for
large $t$. Each new selected prime contributes at most $`2e^{-t}`$.
This requires $`K_s\ge t^2/4`$ and the same moment estimate applies.
These errors are $`o(p_t)`$ by (3).

## 4. The two quadratic averages

Set $`H(x)=x+x^2/4`$. First, by (3),

```math
 \mathbf E[H(V_t)\mid A_t]=B+o(1),\qquad
 \mathbf E[H(V_s)\mid A_t]=B+o(1),\qquad
 B=a\log(1/a)+\frac{1-a^2}{8}.
 \tag{6}
```

For the second assertion, keep from $`\Pi_t`$ only points above $`aq`$
and divide their positions by $q$. On $`[a,1/q]`$ the limiting intensity
remains $`du/u`$. The new primes give an independent Poisson process
in the limit on $`(1/q,1]`$ by Mertens' estimate and independence,
with bounded moments of every fixed order. For example their joint
factorial moments on disjoint intervals follow by multiplying the sums
of reciprocal primes and discarding repetitions at cost $`o(1)`$.
No fixed endpoint has positive probability of a point in the limit.
The moment bounds justify convergence of the two quadratic expectations.

To evaluate $B$, the first point of $`\Pi`$, when present, has
unconditional density $`a/r^2`$ on $`a\lt r\lt1`$, since vacancy up
to $r$ has probability $`a/r`$. The remaining process above $r$ is
independent with intensity $`du/u`$ there. Thus given the first point
$r$, the sum defining $v$ has mean $`2r-1+1-r=r`$ and variance
$`(1-r^2)/2`$. Integrating the mean and the second moment
$`(1+r^2)/2`$ gives (6).

Second, the new increment of $S$ has mean $`s-t+o(t)`$ and variance
$`(s^2-t^2)/2+o(t^2)`$, by partial summation of the prime number
theorem. The sum of $`(\log p)^2/p^2`$ is bounded. Conditional on the
past through $t$, with $`X_t=x`$, we therefore have

```math
 \mathbf E X_s=x/q+o(1),\qquad
 \mathrm{Var}(X_s)=(1-q^{-2})/2+o(1),
```

where the errors are deterministic. For $`1\lt\kappa\lt2`$ this gives
the uniform conditional bound

```math
 \mathbf E[q^\kappa H(X_s)-H(X_t)\mid (B_p)_{p\le e^t}]
 \le D_\kappa(q)+o(1),
 \qquad
 D_\kappa(q)=\frac{q^\kappa-q^{\kappa-2}}8+
             \frac{(q^{\kappa-1}-1)^2}{1-q^{\kappa-2}} .
 \tag{7}
```

Indeed the quadratic coefficient in $x$ is
$`-(1-q^{\kappa-2})/4`$, the linear coefficient is
$`q^{\kappa-1}-1+o(1)`$, and the constant term is
$`(q^\kappa-q^{\kappa-2})/8+o(1)`$. Maximize this concave quadratic
over all real $x$ with $q$ fixed. No bound on the conditional mean of
$`S_t`$ is needed.

## 5. Accounting for paths that leave the neighborhood

Let

```math
 U_t=H(X_t)-H(V_t),\qquad
 F_t=t^\kappa\mathbf E[(U_t+\delta)\mathbf1_{A_t}].
```

The purpose of the $`\delta`$ term is to pay for a possible small
negative value of $`U_s`$ on leaving. By (3), (4), monotonicity of
$H$ on $`[-1,\infty)`$ and the exceptional-event bound,

```math
 F_t\ge (\delta/2)t^\kappa p_t.
 \tag{8}
```

On $`A_t`$ with $`K_s\le t^2`$, the alternatives after (4) give
$`U_s\ge0`$ in the first case, and otherwise

```math
 U_s\ge H(V_s-\delta)-H(V_s)
       \ge-\delta(1+J/2).
```

We take $`\delta\lt1`$. Dropping the paths in $`A_t\setminus A_s`$
when averaging $`U_s+\delta`$ can therefore increase the answer by
at most $`\frac12\delta\,p_t(\log q+o(1))+o(p_t)`$, since $J$ is
independent of $`A_t`$ and has mean $`\log q+o(1)`$.
Adding the paths in $`A_s\setminus A_t`$ costs only $`o(p_t)`$ by (5).
Consequently (6) and (7) give

```math
 F_{qt}-F_t\le t^\kappa p_t\left(
 D_\kappa(q)-(q^\kappa-1)B
 +(q^\kappa-1)\delta
 +\tfrac12 q^\kappa\delta\log q + o(1)\right).
 \tag{9}
```

The sign is strict for suitable fixed $`q,\kappa`$. Indeed as
$`q\downarrow1`$ the first two terms divided by $`\delta=q-1`$
tend to

```math
 \frac14+\frac{(\kappa-1)^2}{2-\kappa}-\kappa B.
```

At $`\kappa=4/3`$ this is $`5/12-4B/3\lt0`$, since
$`B=(7/10)\log(10/7)+51/800>5/16`$.
For instance use the first two positive terms
$`2(3/17+(3/17)^3/3)`$ in the expansion of $`\log(10/7)`$.
The last two explicit terms in (9) are $`O(\delta^2)`$.
By continuity we can first fix $`\kappa>4/3`$ close enough to
$`4/3`$, then fix $q$ close enough to one. Now use the sequential
uniformity in section 2. There are $`t_0`$, $`\varepsilon>0`$ and
$`c>0`$ such that

```math
 F_{qt}\le F_t-c t^\kappa p_t
 \qquad(t_0\le t,\ qt\le T).
```

The initial $`F_{t_0}`$ is bounded independently of $T,E$ since the
cutoff is fixed. Summation and (8), also at the last scale, prove
$`\sum_{t_j\le T}t_j^\kappa p_{t_j}\ll 1`$. Apply (3) to obtain (2).

## 6. From one slope range to all positive derivatives

The distribution function $G$ is continuous. For fixed $`d_0,d_1,r_0`$
and $`\varepsilon`$ as in the theorem, the points in any fixed compact
interval satisfying (1) for all $`0\lt |s|\le r_0`$ form a compact set
$E$. Indeed one may take a convergent subsequence of the slope
parameters in $`[d_0,d_1]`$ when checking closedness. If $E$ is
nonempty, (2) with arbitrary $T$ gives

```math
 \sum_{j\ge0} t_j^\kappa |E_{R_{t_j}}|\lt\infty .
 \tag{10}
```

For any disjoint packing by intervals with centers in $E$, group their
radii $r$ by $`R_{t_{j+1}}\lt r\le R_{t_j}`$. The intervals in a group
lie in $`E_{R_{t_j}}`$. Their total cost for the gauge $g$ is at most
$`C t_j^\kappa |E_{R_{t_j}}|`$, since $`\log(1/r)\le t_{j+1}`$.
By (10) the supremum of the cost tends to zero as the allowed radii
tend to zero. Thus $E$ has zero packing premeasure. For Hausdorff
measure one can also take a maximal separated set at $`R_{t_j}`$
and cover by the doubled intervals, at cost tending to zero by (10).

Use compact intervals exhausting the positive half-line, slope
intervals $`[1/m,m]`$ and reciprocal integer radii. Their countable
union of such sets contains all positive finite derivative points
of $G$. Hence the union has zero packing measure and zero Hausdorff
measure for $g$. Finally $`G(y)=1-f(e^{-y})`$ by continuity. Interior
positive finite derivatives correspond under this change of variables.
The map and inverse are Lipschitz on compact subintervals and
$`g(Cr)\asymp_C g(r)`$ for fixed $`C>0`$. This proves the assertion
for $f$.
