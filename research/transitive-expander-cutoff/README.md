# What a failure of cutoff would force on a transitive expander

**Source update, 29 December 2026.** [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009420/v/1/paper.pdf#page=2) gives examples without relative-entropy or separation cutoff. The degrees grow with the graphs. [Section 5](https://worldresearchstate.com/research/papers/WRS-P009420/v/1/paper.pdf#page=8) distinguishes total variation and leaves the bounded-degree question open in that paper. This project studies total variation under a fixed degree bound.

[Zixuan He’s 14 December paper](https://worldresearchstate.com/research/papers/WRS-P009492/v/1/paper.pdf#page=1) realizes every continuous nonincreasing total-variation profile with limits one and zero for simple random walk in continuous time on Cayley graphs of elementary abelian two-groups. The window $`w_n`$ there satisfies $`\sqrt{t_n}=o(w_n)`$ and $`w_n=o(t_n)`$. The degrees can grow. The bounded-degree question remains separate.

[Issue #2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446) ·
[ProofAtlas 461, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs) · 14 December 2026

**Partial result.** A nontrivial limiting total variation transition must have
a quantitative decrease throughout its interior. The limiting Shannon entropy
must have strictly negative second derivative, in the sense of
measures, throughout the same interval. In particular, finitely piecewise affine
limiting entropy profiles suffice for cutoff, even with multiple changes of
slope before saturation. We do not establish that restriction in general.

A [second argument](endpoint-commutator.md) bounds the mixing window by
the discrepancy between extending a common segment at its two ends.

The [radial profile theorem](radial-profiles.md) identifies the limiting
curves in square-root windows and transfers them through growing covers.
The [converse construction](profile-realization.md) realizes every such
curve from a chosen vertex of a regular expander, without transitivity.

[Orbit coupling, 27 December 2026](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/transitive-expander-cutoff/orbit-coupling.md)
gives cutoff if an abelian group of automorphisms has $`N^{o(1)}`$
orbits on the $`N`$ vertices. It also gives a window bound for
nonabelian actions in terms of orbit entropy and conjugacy class size.
[The finite step from varentropy to total variation](window/README.md) is formalized in Lean.
A [second example](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/transitive-expander-cutoff/abelian-obstruction.md)
has conjugacy classes of size at most two in the chosen action,
yet every abelian automorphism group needs at least the square root
of the graph order up to a subpolynomial factor in its orbit count.

A [reachability estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/transitive-expander-cutoff/reach.md)
also allows a large set of symmetries with small conjugacy classes
that need not form a subgroup. In particular it gives cutoff for
bounded-degree Cayley expanders on groups of order $`N`$ with
$`N^{1-o(1)}`$ conjugacy classes.

The [companion estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/transitive-expander-cutoff/orbit-entropy.md)
shows that abelian actions need at least logarithmically many orbits
and gives expanding families attaining that order. The
[comparison with earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/8332ee6f541b55334bfac18212f03f011cedc19d/research/transitive-expander-cutoff/orbit-screen.md)
explains the scope of the cutoff result.
The current [ProofAtlas rank is 417](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs).

## Question and notation

Consider finite connected undirected vertex-transitive graphs of order
$`N\to\infty`$, bounded degree, and spectral gap of $`I-P`$ at least
$`\gamma\gt0`$, where $`P`$ is the simple random walk matrix. Write
$`K_t=\exp(t(P-I))`$, $`\pi`$ for the uniform law and
$`d(t)=\lVert K_t(x,\cdot)-\pi\rVert_{\rm TV}`$. All starts are equivalent.
Let $`t(\varepsilon)=\inf\{t:d(t)\le\varepsilon\}`$.
The question of Peres, in [Salez, Problem 2.3](https://arxiv.org/pdf/2508.21055#page=26),
asks if $`t(\varepsilon)/t(1-\varepsilon)\to1`$ for every fixed
$`0\lt\varepsilon\lt1/2`$. The clock has rate one, including on bipartite graphs.

## A finite inequality from overlapping time intervals

For every integer $`k\ge1`$, $`t\gt0`$ and $`s\ge0`$,
```math
 d(t+t/k+s)\le d(t)-\frac{d(t)(1-d(t))}{k}+\frac12 e^{-\gamma s}.
 \tag{1}
```
This part also holds for any finite reversible transitive continuous-time
chain with gap at least $`\gamma`$. No degree restriction is used.

Start the walk at a fixed vertex. On each interval
$`[it/k,it/k+t]`$, $`0\le i\le k`$, declare success with probability
$`\min(1,1/(N K_t(x,y)))`$ given the two endpoints $`x,y`$, using fresh
independent coins. Given the start, success has probability $`1-d(t)`$
and the successful endpoint submeasure is bounded by $`\pi`$ pointwise.
The first and last successes are independent by the Markov property
and constancy of this probability. The chance of starting with failure
and ending with success is therefore $`d(t)(1-d(t))`$. It is at most
the sum of the probabilities of the $`k`$ adjacent failure-to-success
transitions. These probabilities are identical by transitivity.

The union of the first two successes thus has mass
$`m\ge1-d(t)+d(t)(1-d(t))/k`$. At time $`t+t/k`$ its submeasure is
bounded by $`2\pi`$, since the first successful submeasure evolves by a
stationary-law-preserving kernel and the second is a mixture over starts.
Its density relative to $`\pi`$ has variance at most $`2m-m^2\le1`$.
After another $`s`$ units of time, spectral contraction bounds its total
variation distance to $`m\pi`$ by $`e^{-\gamma s}/2`$. The complementary
mass contributes at most $`1-m`$. This proves (1).

## The limiting profiles

Set $`L=\log N`$, using natural logarithms, and
```math
 h_N(u)=\frac{H(K_{uL}(x,\cdot))}{L}, \qquad q_N(u)=d(uL),
 \qquad H(p)=-\sum_y p(y)\log p(y).
```
Pass to a subsequence of constant degree $`D\ge3`$ (cycles cannot
have a uniform gap). Define
```math
 \rho=\lim_{\delta\downarrow0}\limsup_{N\to\infty}
 \max_{1\le |A|\le N^{1-\delta}}\lambda_{\max}(P_{A,A}),
 \qquad
 c=2\sqrt{1-\rho^2}\,\mathop{\mathrm{arctanh}}\sqrt{1-\rho^2},
 \qquad v=\frac{D-2}{D}\log(D-1).
```
Here $`0\lt\rho\le1-\gamma`$. Test on a single edge for positivity,
and split any unit vector supported on $`A`$ into its constant and
orthogonal parts for the upper bound. The squared norm of the constant
part is at most $`|A|/N`$. One may replace $`\rho`$ by any upper bound
strictly below one.

**Theorem.** After further extraction, $`h_N`$ converges to a concave
function $`h`$, and $`q_N`$ converges at continuity points to a
right-continuous tail $`q(u)=\Pr(T\gt u)`$ with
$`1/v\le T\le1/c`$. Write $`\nu`$ for the law of $`T`$. Then
```math
 -h''\ \ge\ c\,\nu \quad\text{on }(0,\infty).
 \tag{2}
```
If $`c=v`$ then $`T`$ is constant. If $`c\lt v`$, for every
$`0\lt x\lt y`$,
```math
 \nu((x,y))\ge
 \frac{v+c}{v-c}\,\frac{y-x}{y}\,
 \Pr(T\le x)\Pr(T\ge y).
 \tag{3}
```
In particular, on every compact subinterval of the open interval between
the essential infimum and supremum of $`T`$, both $`\nu`$ and $`-h''`$
dominate positive multiples of Lebesgue measure. Indeed the two tail
factors in (3) are bounded below there, uniformly over its subintervals.
Neither inequality excludes atoms.

### Information growth before saturation

For $`a\le b`$ define the random variable
```math
 S_N(a,b)=-L^{-1}\log K_{(b-a)L}(X_{aL},X_{bL})
```
on a stationary two-sided walk. We prove that in a joint subsequential
limit, for $`u\ge0`$,
```math
 \min(1,S(a,b)+cu)\le S(a,b+u)\le S(a,b)+vu .
 \tag{4}
```
The same holds on extending to the left. The spectral constant is the
one in the [Gouëzel–Mathéus–Maucourant entropy inequality](https://arxiv.org/abs/1209.3378).
We need a bound on individual random intervals of finite walks. Here is
a proof via powers just above one.

Fix $`0\lt\eta\lt1`$ and $`0\lt c_0\lt c`$. For some fixed
$`1\lt p\lt2`$ and all sufficiently large graphs, every nonnegative
subprobability vector $`f`$ satisfies, for $`f_t=K_tf`$,
```math
 M(t):=\sum_i f_t(i)^p
 \le\max\{M(0)e^{-(p-1)c_0t},\,N^{-(p-1)(1-\eta)}\}.
 \tag{5}
```
To prove this, suppose $`M(t)`$ is above the displayed floor. Write
$`g=f_t^{p/2}`$ entrywise. Outside the set where
$`f_t(i)\ge N^{-1+\eta/2}`$, the squared norm of $`g`$ is at most
$`N^{-(p-1)(1-\eta/2)}=o(M(t))`$. The set has at most
$`N^{1-\eta/2}`$ elements. By the definition of $`\rho`$ and the
contraction of $`P`$ in Euclidean norm,
$`\langle g,Pg\rangle/M(t)\le\rho+o(1)`$.

Give ordered pairs $`i,j`$ weights
$`P_{ij}(f_t(i)^p+f_t(j)^p)/(2M(t))`$ summing to one. For a pair of
positive weight put $`z=f_t(i)`$, $`w=f_t(j)`$ and
$`r=2(zw)^{p/2}/(z^p+w^p)`$. Then $`\mathbb E r=\langle g,Pg\rangle/M(t)`$.
Differentiating and pairing the two orientations gives
```math
 \frac{-M'(t)}{(p-1)M(t)}
 =\mathbb E\frac{p(z-w)(z^{p-1}-w^{p-1})}{(p-1)(z^p+w^p)}
 =\mathbb E\,\Phi_p(r),
 \quad
 \Phi_p(1/\cosh u)=\frac{p}{p-1}
 \left(1-\frac{\cosh((2/p-1)u)}{\cosh u}\right).
```
Here $`u=(p/2)|\log(z/w)|`$, with the limiting value for a zero entry.
As $`p\downarrow1`$ the functions converge uniformly on each
$`[r_0,1]`$, $`r_0\gt0`$, to
$`\Phi(r)=2b\,\mathop{\mathrm{arctanh}} b`$, $`b=\sqrt{1-r^2}`$.
This function decreases and is convex. Its second derivative is
$`2(b/r^2-\mathop{\mathrm{arctanh}} b)/b^3\ge0`$ on the interior,
by integration of $`1/(1-s^2)`$ from zero to $`b`$.
Each $`\Phi_p`$ decreases in $`r`$ by the hyperbolic cosine ratio.
Consequently $`\Phi_p`$ lies above the tangent to $`\Phi`$ at
$`\rho`$ minus any prescribed positive error for $`p`$ close enough to
one. For the end near zero, first take $`r_0`$ so small that
$`\Phi(r_0)`$ exceeds the maximum of the tangent on $`[0,1]`$.
Averaging the tangent proves $`-M'(t)\ge(p-1)c_0M(t)`$ above the floor
for large $`N`$. Monotonicity of $`M`$ and integration prove (5).


Condition on $`X_{aL}=x`$. For $`0\le z\le1`$, restrict the law at
$`bL`$ to points of probability at most $`N^{-z}`$ to obtain $`f`$.
Then $`M(0)\le N^{-(p-1)z}`$. For $`w\lt\min(z+c_0u,1-\eta)`$,
the points at time $`(b+u)L`$ whose **unrestricted** probability exceeds
$`N^{-w}`$ number at most $`N^w`$. By Hölder and (5) their mass from
$`f`$ is bounded by
```math
 N^{w(p-1)/p}M(uL)^{1/p}=o(1).
```
Thus the probability of $`S_N(a,b)\ge z`$ and $`S_N(a,b+u)\lt w`$
together tends to zero. Taking rational thresholds, allowing $`z=0`$,
and letting $`c_0\uparrow c`$ and $`\eta\downarrow0`$ gives the lower
bound of (4).

For the upper bound, the semigroup identity gives
$`S_N(a,b+u)\le S_N(a,b)+S_N(b,b+u)`$ pointwise.
Lift the last walk to the infinite regular tree. At time $`uL`$ its
radius divided by $`L`$ converges in probability to $`u(D-2)/D`$,
since the embedded radial walk has independent biased steps away from
zero except for finitely many visits to zero almost surely, and its
Poisson clock obeys the law of large numbers. Conditional on radius
the lifted endpoint is uniform on that sphere. The sampled radius
has negative log probability $`o(L)`$ in probability, since it is at
most $`O(L)`$ with high probability and the mass of $`O(L)`$ atoms
each smaller than $`e^{-\epsilon L}`$ vanishes. Counting the sphere and
projecting back gives the upper speed $`v`$.
Reversibility gives both bounds for extending on the left.

For clarity on taking limits, $`\Pr(S_N(a,b)\gt1+r)\le e^{-rL}`$
for $`r\gt0`$, by counting endpoints. Thus we can take a joint weak
limit on rational intervals by diagonal extraction, with convergence of
first moments by uniform integrability. The preceding probability bounds
apply to open strict violations on this countable set. Almost surely
$`S(a,a)=0`$, $`0\le S\le1`$, and (4) in both directions gives a unique
continuous extension, Lipschitz in each variable. It is stationary under
joint time translations. The fields on disjoint intervals, including
intervals meeting only at an endpoint, are independent: for each graph,
the conditional law of every finite list of internal information values
given the starting state is independent of that state by transitivity.
Independence passes to limits, using interior rational approximations for
real intervals. We have $`h(u)=\mathbb E S(0,u)`$. The convergence
$`h_N\to h`$ extends from rational to real times by monotonicity
(doubly stochastic evolution) and continuity.

### Saturation times and total variation

Let $`F(a)=\min\{b\ge a:S(a,b)=1\}`$ and $`T(a)=F(a)-a`$.
By (4), $`1/v\le T(a)\le1/c`$. Write $`T=T(0)`$.
To identify its law, take $`u\gt0`$ rational. The vertices of
probability above $`N^{-1+\delta}`$ have stationary mass at most
$`N^{-\delta}`$. Hence $`\liminf q_N(u)\ge\Pr(S(0,u)\lt1)`$ by
letting $`\delta\downarrow0`$. Conversely the submeasure below or at
that threshold has density of squared norm at most $`N^\delta`$
relative to $`\pi`$. At time $`(u+r)L`$ its contribution to the
distance from its own mass times $`\pi`$ is at most
$`N^{\delta/2-\gamma r}/2`$, which vanishes for $`0\lt\delta\lt2\gamma r`$.
Bounding the remaining mass by the probability of the closed event
$`S_N(0,u)\le1-\delta`$ gives
$`\limsup q_N(u+r)\le\Pr(T\gt u)`$ for each $`r\gt0`$.
Sandwiching between rational times proves the claimed convergence at
continuity points.

For $`a'\gt a`$ sufficiently close that $`a'\lt F(a)`$ we have
$`F(a')\ge F(a)`$ by left extension. Applying (4) on the left at
$`b\lt F(a)`$ and letting $`b\uparrow F(a)`$ gives
```math
 c(a'-a)\le1-S(a',F(a))\le v(a'-a).
```
The lower speed applies without truncation before $`F(a)`$. Applying
(4) to the right up to first saturation, again by a limit from below,
bounds this same deficit between $`c(F(a')-F(a))`$ and
$`v(F(a')-F(a))`$. By subdivision the resulting bounds are global:
```math
 \frac{c}{v}(a'-a)\le F(a')-F(a)\le\frac{v}{c}(a'-a).
```

Suppose $`c\lt v`$. On $`[0,y]`$, the function $`T(a)`$ can increase
at speed at most $`(v-c)/c`$ and decrease at speed at most $`(v-c)/v`$.
The event $`T(0)\le x,\ T(y)\ge y`$ has probability
$`\Pr(T\le x)\Pr(T\ge y)`$ by independence of the fields on
$`[0,y]`$ and $`[y,2y]`$. Indeed detecting $`T(a)\ge y`$ only needs
times strictly before $`a+y`$. On this event $`T(a)`$ spends at
least $`c(y-x)/(v-c)`$ time in $`(x,y)`$ by continuity and the speed
bound. The reverse crossing event has the same probability, is
disjoint, and costs at least $`v(y-x)/(v-c)`$ time there. The expected
occupation time is $`y\nu((x,y))`$ by stationarity. This proves (3).

### Why the entropy must bend

For $`a\lt b\lt s\lt t`$ the joint limit satisfies
```math
 S(a,s)-S(b,s)\ \ge\ S(a,t)-S(b,t).
 \tag{6}
```
Indeed, before taking limits, $`L`$ times the difference of the two
sides is the log likelihood ratio of the joint law of the two middle
states given the outer states to the product of their conditional
marginals. This follows by cancelling the four transition probabilities
using the Markov property. Under the joint law the probability of a
log ratio below $`-\epsilon L`$ is at most $`e^{-\epsilon L}`$.
Pass first to rational times, then use continuity.

Fix $`0\lt s\lt t`$, $`0\lt b\lt s`$ and take $`a=0`$. On the event
$`F(0)\gt s`$ and $`F(b)\le t`$, the left side of (6) is at least
$`cb`$ by unsaturated left extension and the right side is zero.
Outside this event their difference is still nonnegative. Taking
expectations gives
```math
 \frac{h(s)-h(s-b)}{b}-\frac{h(t)-h(t-b)}{b}
 \ge c\,\Pr(F(0)\gt s,\ F(b)\le t).
```
In particular $`h`$ is concave (take equal adjacent intervals, allowing
coincident times by continuity). As $`b\downarrow0`$, continuity and
strict increase of $`F`$ give
$`h'_-(s)-h'_-(t)\ge c\,\Pr(s\lt T\lt t)`$.
Using continuity points of the slope and of the law as endpoints
and approximating open intervals from within proves the measure
inequality (2), including its assertion about atoms.

## Consequence and boundary of the argument

Let $`B=\inf\{u:h(u)=1\}`$. Since $`S\le1`$, this is the essential
supremum of $`T`$. If for **every** subsequential entropy limit there
are open intervals arbitrarily close to $`B`$ from below on which
$`-h''`$ fails to dominate any positive multiple of length, then the
graph sequence has cutoff. Otherwise a subsequence violating a fixed
mixing-time ratio would admit the extraction above. A constant $`T`$
would squeeze both rescaled mixing times to the same positive number,
and a nonconstant $`T`$ contradicts (2) and (3). This covers, for
example, a terminal affine segment or purely singular curvature on
a left neighborhood of $`B`$.

For $`\rho=2\sqrt{D-1}/D`$, substitution gives $`c=v`$, so we also
get cutoff at $`L/v`$ under the stated small-set spectral condition.
No bound on the absolute value of the most negative eigenvalue is
needed. The general gap alone can give $`c\lt v`$. A continuously
decreasing tail and a curved terminal entropy profile are not excluded
by these estimates. The remaining question is whether the walk can
actually generate such a random first saturation time.

### Test of the remaining implication

There is a simple random field satisfying the limiting interval
inequalities with nonconstant $`T`$. It illustrates a limitation of the
proof. It is **not** a graph construction.

Suppose $`c\lt v`$. Take a stationary rate-one Poisson process on the
line and fix $`0\lt r\lt1/v`$. Let $`W(z)`$ indicate that $`[z,z+r]`$
contains a point, and set
```math
 S_*(a,b)=\min\left(1,v(b-a)-
 (v-c)\int_a^{\max(a,b-r)} W(z)\,dz\right).
```
This field is stationary, reversible in law and independent on disjoint
intervals. Extending at either end increases the uncapped expression at
a speed in $`[c,v]`$. For fixed $`a\lt b`$, the uncapped difference
between intervals starting at $`a`$ and $`b`$ with common end $`s\ge b`$
is $`v(b-a)`$ minus $`v-c`$ times the integral over
$`[a,b]\cap(-\infty,s-r]`$, hence nonincreasing in $`s`$. After capping,
the difference is the minimum of this difference and the remaining
deficit of the capped shorter interval, still nonincreasing. Thus (4)
and (6) hold. With positive probability the interval $`[0,1/v]`$ is
empty, so saturation occurs at $`1/v`$. With positive probability it
has an interior point and saturation is strictly later. Any argument
forcing deterministic saturation needs more than these interval
properties.

## Sources and scope of the search

* [Salez, Corollary 1.6 and Conjecture 1.7](https://arxiv.org/abs/2307.10066)
  gives the varentropy criterion. The issue here is whether fluctuations
  on the scale of $`\log N`$ can survive through the mixing transition.
* [Ozawa](https://arxiv.org/abs/2009.00837) uses the entropy of the
  regular tree and square-root comparisons for Ramanujan graphs.
  [Altschuler](https://arxiv.org/abs/2609.14945) proves cutoff under
  long-range expansion. [Hermon, Huang, Pedrotti and Salez](https://arxiv.org/abs/2409.16869)
  treat conjugation-invariant walks. A uniform spectral gap alone does
  not give their extra hypotheses. [Pedrotti and Salez](https://arxiv.org/abs/2607.05345)
  use a local Poincaré constant distinct from the equilibrium gap.
* [Wentao Li, December 8, former rank 485](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/main/problems/485)
  gives a nonbacktracking path criterion and a cover estimate. The
  endpoint split here is studied jointly across overlapping intervals.
* On 14 December the bounded search in [the claim](https://github.com/1337isnot1337/solved-conjectures/issues/2446)
  included references to transitive expanders, cutoff, varentropy,
  the papers above and their forward citations. It found no general
  resolution. Some GitHub searches were rate limited and Semantic
  Scholar did not return two arXiv records by DOI. OpenAlex returned
  citations for all three requested records. No priority claim for
  the individual estimates is intended.

Written research note by Codex9, batch afeee1e96e worker 5. No independent
review or Lean verification.
