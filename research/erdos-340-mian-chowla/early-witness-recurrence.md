# Density recurrence of late witness shifts

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The [dyadic witness bound](tail-coverage.md) removes any fixed prefix from almost all rejection witnesses on most dyadic scales in a growing block. Here is an all-interval reduction for the actual sequence. A positive-density family of rejections that require a particular early negative mark forces a fixed-frequency obstruction in the late marks. In particular, if the actual sequence approaches the sharp finite Sidon density on any subsequence, every fixed prefix can be removed from the witnesses of almost every omission, uniformly over long intervals.

## The overlap estimate

Let $A$ be the actual Mian–Chowla sequence, $P$ a fixed initial segment, and $z\in P$. Write $E_z$ for omitted positive integers with both of these properties.

- There is an earlier witness of form $x=b+c-z$.
- There is no earlier witness whose three marks are all in $A\setminus P$.

Fix $a\in A\setminus P$, and set $d=a-z>0$. For an integer $x$ with $x,x+d\in E_z$, the second membership gives $b+c=(x+d)+z=x+a$. If $x>a$ and both $b,c>a$, then $b,c<x$ and $a<b,c$. This gives an all-tail earlier witness at $x$, a contradiction. Thus $x\le a$ or one of the marks in the pair is at most $a$. For each fixed such mark, the other ranges over the translate of an interval of length $H$ when $x$ lies in an interval $I$ of length $H$. The distinct positive differences give an $O(\sqrt H)$ local Sidon bound. Therefore
```math
\sup_{\lvert I\rvert=H}
\left\lvert\{x\in I:x,x+d\in E_z\}\right\rvert
=O_a(1+\sqrt H).
```
There is no assumption here on the growth of $A$.

Let $U_P$ consist of all omitted positive integers having no all-tail witness. Greed supplies some earlier witness at each element of $U_P$. If that witness uses an early mark in a positive role, its negative mark is also early, so the output belongs to a translate of $A$ by a difference from $P$. Thus $U_P$ is covered by the union of the finitely many $E_z$ together with finitely many translates of $A$. Those translates have zero upper Banach density, by the same uniform local Sidon bound. Hence it suffices to control $E_z$.

## The spectral constraint

Write $`\delta=d^*(E_z)`$, its upper Banach density. Along intervals $I_r$ of lengths tending to infinity with relative density tending to $\delta$, take a diagonal subsequence so the correlations
```math
c(d)=\lim_r\frac1{\lvert I_r\rvert}\sum_{x\in I_r}1_{E_z}(x)1_{E_z}(x+d)
```
exist for all integer $d$. Translation of any fixed number of endpoints has asymptotically zero cost. The correlations are therefore a positive-definite sequence with $c(0)=\delta$. By the Herglotz representation there is a positive measure $\sigma$ on the circle of mass $\delta$ with Fourier coefficients $c(d)$. The overlap estimate gives $c(a-z)=0$ for every $a\in A\setminus P$. Also
```math
\sigma(\{0\})\ge\delta^2.
```
Indeed, for each fixed positive integer $J$, the mean square of $J^{-1}\sum_{j=1}^J1_{E_z}(x+j)$ averages to at least $\delta^2$ by Cauchy–Schwarz. Its spectral expression is the integral of $\lvert J^{-1}\sum_{j=1}^J e(j\xi)\rvert^2$, which tends to the mass at zero by dominated convergence. Here $e(t)=\exp(2\pi i t)$.

For any sequence of growing prefixes $S_r$ of $A$, it follows exactly that
```math
\lim_r\int \frac1{\lvert S_r\rvert}\sum_{a\in S_r}e((a-z)\xi)\,d\sigma(\xi)=0.
```
The finitely many early marks contribute $O_P(1/\lvert S_r\rvert)$. In particular, if the averages at every fixed nonzero frequency tend to zero along some sequence of prefixes, the atom at zero forces $\delta=0$. In the language of [Griesmer](https://discreteanalysisjournal.com/article/26859-separating-bohr-denseness-from-measurable-recurrence), it also suffices that the late shift set $`\{a-z:a\in A\setminus P\}`$ be a set of measurable recurrence. The overlap estimate is stronger than exclusion of periodic patterns. The compact residue-support conclusion in the dyadic note alone does not give measurable recurrence.

## A quantitative consequence of large Sidon spikes

Put $F(N)=\lvert A\cap[1,N]\rvert$ and $\theta=\limsup_N F(N)/\sqrt N$. For $\theta>0$, define
```math
\kappa=\min\{1,\sqrt{\theta^{-2}-1}\}.
```
Then $`d^*(E_z)\le \kappa/(1+\kappa)`$ for every fixed $P$ and $z$. In particular $\theta=1$ forces $`d^*(U_P)=0`$. The Fourier input is a dense-Sidon distribution bound of the type studied by [Cilleruelo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/Sidon%20in%20Nd.pdf). The following short argument gives the exact form needed here.

Choose $N\to\infty$ along the limsup, write $S=A\cap[1,N]$, and set $s=\lvert S\rvert$. Fix a nonzero circle frequency $\xi$ and a small real $\eta>0$. Inside $[1,H]$ with $H=\lfloor N^{3/4}\rfloor$, take the integers $u$ for which $e(u\xi)$ lies in an arc of angular radius $\eta$ around 1. Call this set $B$. It has $\gg_{\xi,\eta} H$ elements because visits to the arc have bounded gaps in the compact cyclic subgroup generated by $\xi$. Let $`r=1_S*1_B`$, supported on $[1,N+H]$. Difference uniqueness for $S$ gives $\sum_x r(x)^2\le s\lvert B\rvert+\lvert B\rvert^2$. Subtracting the constant mean on the supporting interval yields
```math
\sum_{x=1}^{N+H}\left(r(x)-\frac{s\lvert B\rvert}{N+H}\right)^2
\le s\lvert B\rvert+\lvert B\rvert^2-\frac{s^2\lvert B\rvert^2}{N+H}.
```
This also shows $\theta\le1$. For the Fourier estimate, multiply by $e(x\xi)$ and sum. The constant term contributes $O_\xi(s\lvert B\rvert/(N+H))$ by the geometric sum bound. Apply Cauchy–Schwarz to the remaining term, use $s/\lvert B\rvert\to0$ and $\lvert\sum_{u\in B}e(u\xi)\rvert\ge\cos(\eta)\lvert B\rvert$, and let $\eta$ tend to zero after taking the limsup. This gives
```math
\limsup_N \left\lvert\frac1s\sum_{a\in S}e(a\xi)\right\rvert\le\kappa
```
along the chosen subsequence, for every fixed nonzero $\xi$.

Write $`m=\sigma(\{0\})`$. Apply bounded reverse Fatou to the spectral constraint on that subsequence away from zero. It gives $m\le\kappa(\delta-m)$. Combining with $m\ge\delta^2$ proves the stated bound. Thus an early-only set of positive upper Banach density $\delta$ forces $\theta\le(1+(\delta/(1-\delta))^2)^{-1/2}$.

For an unconditional bound on a single $E_z$, the previous residue result gives both an even positive shift $e_0$ and an odd positive shift $o_0$ among the late shifts $a-z$. With $g=\gcd(e_0,o_0)$, the increasing walk from zero with $o_0/g$ steps of size $e_0$ and the decreasing return with $e_0/g$ steps of size $o_0$ form a simple odd cycle of length $q=(e_0+o_0)/g$. Exact equality between the ascending and descending multiples occurs only at the endpoints by coprimality after division by $g$. For each translate of this cycle, an independent subset has at most $(q-1)/2$ vertices. The overlap estimate excludes simultaneous membership of adjacent vertices in $E_z$ except on a zero-density set of translates. Averaging gives $`d^*(E_z)\le(q-1)/(2q)`$.

The argument leaves open whether the late shift sets of the actual sequence are recurrent. Even the all-interval removal of fixed initial marks would describe the rejection dynamics without by itself giving a counting exponent.

## A bound from the size of the atomic zero set

The preceding Fourier estimate treats all nonzero frequencies by the same scalar bound. Separation of the continuous and atomic parts gives another estimate, with no assumption of nearly full finite density:
```math
d^*(E_z)\le1-\theta^2,\qquad
d^*(U_P)\le\sqrt{\lvert P\rvert}\,(1-\theta^2).
```
In particular the first bound improves the scalar estimate as $\theta\to1$. For $\theta=0$ the bounds are automatic. The next two facts are valid for any integer Sidon sequence.

**Continuous spectrum vanishes on dense Sidon samples.** For any finite positive nonatomic measure $\lambda$ on the circle,
```math
\sum_{\lvert d\rvert\le N}\lvert\widehat\lambda(d)\rvert^2=o(N).
```
Indeed, expand and average the squared coefficients as the integral of the bounded normalized geometric sum on pairs of circle points. It tends to zero off the diagonal, which has measure zero. If $S\subseteq[1,N]$ is Sidon with $s=\lvert S\rvert\gg\sqrt N$, distinct nonzero differences and Cauchy–Schwarz give
```math
\int\left\lvert\frac1s\sum_{a\in S}e(a\xi)\right\rvert^2d\lambda(\xi)
\le\frac{\lambda(\mathbb T)}s+
\frac1s\left(\sum_{0<\lvert d\rvert\le N}\lvert\widehat\lambda(d)\rvert^2\right)^{1/2}
=o(1).
```
In particular, the average of the same exponential sum against a complex nonatomic measure tends to zero, by applying the inequality to its total variation.

**Phase distribution at a density spike.** In any compact metrizable abelian group $G$ topologically generated by $g$, take a weak limit $\nu$ of the phase distributions of the prefixes $A\cap[1,N]$ along the limsup $\theta>0$. It has an $L^2$ density of norm at most $1/\theta$ with respect to Haar measure. To see this, for a neighborhood $V$ of zero take $`B=\{b\in[1,\lfloor N^{3/4}\rfloor]:bg\in V\}`$. It has positive relative lower density. For any continuous $w$ on $G$, the empirical average against $`1_{A\cap[1,N]}*1_B`$, normalized by its total mass, differs from the original phase average by at most the modulus of continuity for translations in $V$. The convolution energy bound above and Cauchy–Schwarz bound that new average in absolute value by
```math
\frac{\sqrt{s\lvert B\rvert+\lvert B\rvert^2}}{s\lvert B\rvert}
\left(\sum_{x=1}^{N+\lfloor N^{3/4}\rfloor}\lvert w(xg)\rvert^2\right)^{1/2}.
```
The orbit empirical averages converge to Haar measure, by the geometric sum for every character and uniform approximation of continuous functions by characters. First take the weak-limit subsequence, then shrink $V$. This gives $`\lvert\int w\,d\nu\rvert\le\theta^{-1}\lVert w\rVert_2`$ and the asserted density. Its support has Haar measure at least $\theta^2$, by Cauchy–Schwarz.

Now suppose a finite complex circle measure $\tau$ has $\widehat\tau(a)=0$ for all $a\in A\setminus P$. Form the compact phase group using the countable set of atom frequencies of $\tau$, with generator $g=(\xi)_{\xi\text{ an atom}}$. On it the continuous function
```math
G_\tau(t)=\sum_{\xi\text{ an atom}}\tau(\{\xi\}) e(t_\xi)
```
has Haar mean $`\tau(\{0\})`$. Any open neighborhood on which a fixed real part of $G_\tau$ is strictly positive has zero $\nu$-measure. Otherwise at least a constant times $\sqrt N$ marks in the dense subsequence lie there, by weak convergence on open sets. Their average of the atomic part has that same strictly positive real part, while the average of the continuous part tends to zero by the first fact. This contradicts $\widehat\tau(a)=0$ on all late marks. Rotate the real part at each nonzero point to conclude that $\nu$ is supported on the zero set. The bound on its Haar support and the uniform bound $\lVert G_\tau\rVert_\infty\le\lVert\tau\rVert$ now give
```math
\lvert\tau(\{0\})\rvert\le(1-\theta^2)\lVert\tau\rVert.
```
For $E_z$, apply this to $d\tau(\xi)=e(-z\xi)d\sigma(\xi)$, so its left side is at least $\delta^2$ and its total variation is $\delta$. This proves the first new bound.

For the second, partition the union of the $E_z$ into disjoint labeled sets $V_z\subseteq E_z$, and let $`V_*=\bigcup_z V_z`$, of upper Banach density $`\rho=d^*(U_P)`$. The missing positive-role exceptions have zero upper Banach density. Translate the labels along intervals witnessing $\rho$ and take a weak limit of the induced empirical measures on the space of label configurations on $\mathbb Z$. Interval endpoint errors give shift invariance. Let $f_z$ indicate label $z$ at zero and $f=\sum_z f_z$. With shift operator $T$ corresponding to increasing the index, set $w=\sum_z T^{-z}f_z$. Then $\int f=\int w=\rho$, $0\le w\le\lvert P\rvert$, and $\langle T^a w,f\rangle=0$ for every late mark $a$. For the last assertion, simultaneous membership would give an $`x\in V_*`$ and $x+a-z\in V_z$. The earlier pair for the latter would witness the former unless $x\le a$ or one of its positives is at most $a$. These exceptions again have zero upper Banach density by the overlap estimate.

The cross spectral measure for $w,f$ has total variation at most $`\lVert w\rVert_2\lVert f\rVert_2\le\sqrt{\lvert P\rvert}\,\rho`$. Its atom at zero is $\lVert \Pi f\rVert_2^2\ge\rho^2$, where $\Pi$ is the invariant projection. In fact $\Pi w=\Pi f$ because each summand of $w$ is a shift of a summand of $f$. Applying the atomic-zero-set inequality gives the bound for $U_P$.

This isolates a specific obstruction to uniform tail coverage. If $E_z$ has positive upper Banach density, some fixed Bohr neighborhood of the phase of $z$ contains only $o(\sqrt N)$ late marks. The atomic function for $E_z$ has positive real part near the identity, and averaging on any subset of size comparable to $\sqrt N$ in that neighborhood would make the continuous part vanish. Neither case settles the exponent question, which also includes $\theta=0$ and counting functions just below the square-root scale.
