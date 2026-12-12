# Sparse orthogonal products in logarithmic depth

A product that only mixes pairs can control exponentially many prescribed pairs of inputs and tests. The [path construction](paths.md) uses the uniformity of this estimate.

**Theorem.** Let $`N=2^p`$ and fix $`0\lt\delta\lt1`$. Each step independently takes a uniform signed permutation, applies

```math
 (a,b)\longmapsto ((a+b)/\sqrt2,(a-b)/\sqrt2)
```

on consecutive pairs, then takes another independent uniform signed permutation. Write $`U_t`$ for the product through step $`t`$, with $`U_0=I`$. There are constants $`C_1,c>0`$ depending only on $`\delta`$ such that, for $`m\ge C_1 p`$ with $`m=O(p)`$, there is an event $`\mathcal G`$ of probability tending to one on which the following tail bound holds in joint probability. For each **fixed** pair of real unit-ball vectors,

```math
 \Pr\big(\mathcal G\ \text{and}\ |\langle U_m x,y\rangle|>\delta\big)
 \le \exp(-cN).
 \tag{1}
```

In particular, for two sets fixed independently of the product, each of size at most $`\exp(cN/3)`$, with probability tending to one every pair satisfies the inner product bound. The exceptional event outside $`\mathcal G`$ is counted only once. We do not claim an unconditional exponential tail.

The central point is to control how many coordinates can be large **over all times** for an input chosen after seeing the matrices. We first reduce any failure to inputs described by a small number of impulses, then estimate the latter by counting collisions in random matchings.

## A deterministic reduction to impulses

For the moment the matrices $`U_t`$ can be arbitrary orthogonal matrices. Form the $`mN`$ unit vectors $`v_{tj}=U_t^T e_j`$, $`0\le t\lt m`$, writing $`a=(t,j)`$ for their indices. For dyadic $`1\le r\le N`$ and unit $`x`$ let

```math
 M_r(x)=\#\{a:|\langle v_a,x\rangle|\ge1/\sqrt r\},
 \qquad w(r)=1+m\sqrt{r/N}.
```

Choose $`r,x`$ maximizing $`M_r(x)/(r w(r))`$. Set $`S`$ equal to the counted indices, $`M=|S|`$ and $`W=M/r`$. We have $`M>0`$. For any unit vector $`u`$ and any set $`I`$ of at most $`M`$ indices,

```math
 \sum_{a\in I}|\langle v_a,u\rangle|\le 3\sqrt{W|I|}.
 \tag{2}
```

Indeed, for $`1/\sqrt r\le t\le1`$, round $`t^{-2}`$ up to a dyadic $`r'\le r`$. By maximality and monotonicity of $`w`$, the count at threshold $`t`$ is at most $`Wr'\le2W/t^2`$. Hence at rank $`j\le M`$ the modulus is at most $`\sqrt{2W/j}`$, which also covers entries below the threshold $`1/\sqrt r`$. Sum over ranks.

Choose signs $`\sigma_a`$ on $`S`$ making the inner products with $`x`$ positive. Put

```math
 z_I=\frac{\sqrt r}{M}\sum_{a\in I}\sigma_a v_a
 \quad(I\subseteq S),\qquad z=z_S .
```

All these vectors have norm at most 3 by (2). Also $`\|z\|_2\ge\langle x,z\rangle\ge1`$. Thus

```math
 \sum_{a\in S}\sigma_a\langle v_a,z\rangle
 =\frac M{\sqrt r}\|z\|_2^2\ge\frac M{\sqrt r}.
```

The indices where $`|\langle v_a,z\rangle|\ge1/(2\sqrt r)`$ must contribute at least half this lower bound. By (2) with $`u=z/\|z\|_2`$, there are at least $`M/324`$ of them.

Take $`r`$ independent uniform samples $`a_1,\ldots,a_r`$ from $`S`$, with replacement. Write

```math
 Z=\frac1{\sqrt r}\sum_{\ell=1}^r \sigma_{a_\ell}v_{a_\ell}.
```

We claim there is a realization with both of the following properties, for absolute constants $`c_2>0`$, $`C_2\lt\infty`$.

1. At least $`c_2 M`$ indices have $`|\langle v_a,Z\rangle|\ge1/(4\sqrt r)`$.
2. Every partial sum in the formula for $`Z`$ restricted to times up to a cutoff or from a cutoff onward has norm at most $`C_2`$.

For the first assertion fix one of the $`M/324`$ or more indices above. Then $`X=\sqrt r\langle v_a,Z\rangle`$ is a sum of independent variables bounded by one in modulus. Its mean $`\mu`$ has modulus at least $`1/2`$, since $`\mathbb E Z=z`$. If the variance is $`V`$, expansion of the fourth centered moment gives at most $`4V+3V^2`$, since the centered summands have modulus at most two. Hence $`\mathbb E X^4\le C(\mathbb E X^2)^2`$ for an absolute $`C`$. Cauchy–Schwarz on $`|X|\ge1/4`$ gives probability bounded below by an absolute constant, using $`\mathbb E X^2\ge1/4`$. Thus the expected count among $`S`$ is at least $`c_3 M`$ for some absolute $`c_3>0`$.

For the second assertion, the expected prefix at each cutoff is the corresponding $`z_I`$. The expected squared maximum deviation from these means is at most 16. To see this, replace the means by an independent copy of the sample sums, which can only increase the expectation by Jensen's inequality. Exchange each sample and its copy independently with probability one half. This multiplies each difference of contributions by an independent random sign. By the squared triangle inequality it suffices to bound the squared maximum for one signed sample by 4. Conditional on the samples, sort by time. The signed sums over the cutoffs are among the partial sums of independent centered vectors, with expected squared final norm one. The maximal bound follows by the elementary $`L^2`$ martingale inequality. Indeed for maximum norm $`D`$ and final vector $`Y`$, stopping at the first crossing of $`h`$ gives $`h\Pr(D\ge h)\le\mathbb E[\|Y\|_2\,1_{D\ge h}]`$. Integrating and applying Cauchy–Schwarz gives $`\mathbb E D^2\le4\mathbb E\|Y\|_2^2`$.

The reverse ordering handles suffixes. Taking $`C_2`$ sufficiently large, the probability of any violation of the second assertion is less than $`c_3/2`$. Since the count among $`S`$ never exceeds $`M`$, both assertions hold together for some realization, with $`c_2=c_3/2`$.

For such a realization let $`b_t`$ be the sum of the sampled signed standard basis vectors at time $`t`$, divided by $`\sqrt r`$, so $`Z=\sum_t U_t^T b_t`$. Define

```math
 F_t=U_t\sum_{h\le t} U_h^T b_h,\qquad
 B_t=U_t\sum_{h\ge t} U_h^T b_h .
```

Both sequences have norms at most $`C_2`$. Their sum is $`U_t Z+b_t`$. Outside at most $`r`$ exceptional positions, any coordinate of $`U_t Z`$ of modulus at least $`1/(4\sqrt r)`$ thus gives a coordinate of $`F_t`$ or $`B_t`$ of modulus at least $`1/(8\sqrt r)`$.

## Random matchings with fixed impulses

Now fix **in advance** any multiset of $`r`$ signed index pairs, giving the $`b_t`$ above. The forward sequence starts at $`b_0`$ and satisfies

```math
 F_{t+1}=V_{t+1} F_t+b_{t+1},\qquad V_{t+1}=U_{t+1}U_t^T .
```

The backward sequence has the same description in reverse time, since the inverse steps are independent with the same law. In either direction we stop counting as soon as the norm exceeds $`C_2`$, so we will only need the estimate on paths that stay within this bound. We show that with probability tending to one, simultaneously for all multisets as above and both directions, the total number of coordinates of modulus at least $`1/(8\sqrt r)`$ on any such path is at most $`C r w(r)`$.

Here is the one-step inequality. For $`q=64r`$, put $`\Phi_q(u)=\sum_j\min(4q u_j^2,1)`$ and let $`L_q(u)`$ count entries of modulus at least $`1/\sqrt q`$. In the perfect matching of a step on $`u`$, let $`Y`$ count pairs where both moduli exceed $`1/(8\sqrt q)`$. For the output $`u'`$ before adding an impulse,

```math
 \Phi_q(u')-\Phi_q(u)\ge\tfrac12 L_q(u)-3Y .
 \tag{3}
```

Scale both entries of a pair by $`2\sqrt q`$, and write their moduli as $`a\ge b`$. On a pair omitted from $`Y`$ we have $`b\le1/4`$. If $`a\ge2`$, both outputs have modulus greater than one and the gain is at least $`15/16`$. Otherwise the gain is still nonnegative. This follows by conservation of squared norm if neither output exceeds the cap. If the larger output exceeds one then $`a+b>\sqrt2`$, so $`(a-b)/\sqrt2\ge b`$. Each pair counted by $`Y`$ can lose at most two and contributes at most two to $`L_q`$. This proves (3).

Adding the impulses can decrease the potential by at most $`r`$ in total, since they occupy at most $`r`$ positions. The potential and the final count are $`O(r)`$ on the bounded path. It remains to bound the sum of the collision counts.

There are at most $`64q C_2^2=O(r)`$ eligible positions at each step. We may assume this is at most $`N/4`$, since for larger $`r`$ the trivial $`O(mr)`$ count suffices after enlarging the absolute constant. Conditionally on the path so far,

```math
 \mathbb E\binom Yl\le\frac1{l!}\left(\frac{C r^2}{N}\right)^l .
```

Indeed a fixed collection of $`l`$ disjoint pairs occurs with probability $`1/((N-1)(N-3)\cdots(N-2l+1))`$. Use $`2l\le N/4`$ and at most $`(C r^2)^l/l!`$ candidate collections. Larger $`l`$ give zero. After stopping take $`Y=0`$. Expanding $`(1+(e^\theta-1))^Y`$ bounds the conditional exponential moment by $`\exp(C(e^\theta-1)r^2/N)`$. Multiply these bounds by successive conditioning over at most $`m`$ steps.

With $`\theta=\tfrac12\log(N/r)`$, Markov's inequality gives, except with probability at most $`\exp(-10r\log(3emN/r))`$,

```math
 \sum Y\le C\left(mr\sqrt{r/N}+
 \frac{r\log(3emN/r)}{\log(N/r)}\right)\le C' r w(r).
```

For the last inequality split at $`N/r=m`$. If $`N/r\ge m`$ the log quotient is bounded. Otherwise $`m\sqrt{r/N}\ge\sqrt m`$ absorbs a constant times $`1+\log m`$. There are at most $`\binom{2mN+r-1}{r}\le(3emN/r)^r`$ multisets. The union bound over these, the dyadic scales and both directions proves the estimate by (3).

## Uniform spreading and a cut with independent signs

Apply the deterministic reduction on this event. Its two bounded paths give $`c_2 M\le r+2Cr w(r)`$. By maximality we have proved simultaneously for all unit $`x`$ and dyadic $`1\le r\le N`$,

```math
 \#\{(t,j):0\le t\lt m,\ |(U_t x)_j|\ge1/\sqrt r\}
 \le C r(1+m\sqrt{r/N}).
 \tag{4}
```

Write $`h_K`$ for the norm on the $`K`$ largest moduli. For any dyadic $`R\le N`$, grouping entries of size at least $`1/\sqrt R`$ into ranges from $`1/\sqrt r`$ to $`\sqrt{2/r}`$ gives

```math
 \frac1m\sum_{t=0}^{m-1} h_K(U_t x)^2
 \le C\left((p+1)/m+\sqrt{R/N}\right)+K/R .
```

Indeed each range contributes at most $`2/r`$ times its count before dividing by $`m`$, and the smaller entries contribute at most $`K/R`$ per time. First take $`R`$ a sufficiently small fixed dyadic fraction of $`N`$, then $`K`$ a sufficiently small fixed fraction of $`R`$ rounded down, then $`C_1`$ sufficiently large. On the event $`\mathcal G`$ of (4), for every unit-ball input there is a time $`t\lt m`$ with $`h_K(U_t x)\le\delta/4`$.

Realize each step as an extra independent diagonal sign matrix followed by an independent step of the original law. This has the same distribution. For a **fixed** time and pair $`x,y`$, condition on everything except the diagonal there. The input to that diagonal and the test transported back through the remaining steps are then fixed. If the top $`K`$ norm of the input is at most $`\delta/4`$, those coordinates contribute at most $`\delta/4`$ in absolute value. On the remaining coordinates the sum of squares of the sign coefficients is at most $`1/K`$. The probability of an absolute inner product above $`\delta`$ together with this top-norm condition is at most $`2\exp(-\delta^2 K/8)`$ by $`\cosh(t)\le e^{t^2/2}`$.

Sum over the $`m`$ possible times to get (1), with $`c>0`$ independent of the fixed multiple in $`m=O(p)`$. In particular we did not condition the sign estimate on the good event or on a time chosen after seeing the matrices.
