# What can be gained by keeping the sample?

The [extension bound](RATIO.md) for [Davies–Jenssen–Perkins–Roberts, Conjecture 1](https://arxiv.org/pdf/1606.01043v2#page=10) improves the expected size by keeping every vertex of the uniform sample. Here we show that its order of improvement for this task is best possible. We also measure the cost of retaining part of the sample when seeking a nearly maximum independent set. This is an obstruction to one proof strategy. The examples satisfy the conjecture.

## Statement

There is a sequence of graphs $`G`$ of girth tending to infinity, with all degrees $`(1+o(1))d`$ for $`d\to\infty`$, having the following properties. Put

```math
R=\frac{|V(G)|}{d},\qquad we^w=d,\qquad
C=2(1-\log 2),\qquad B(z)=2(\log z-\log\log z)+C.
```

Here $`w>0`$ and logarithms are natural. Let $`I`$ be a uniformly random independent set of $`G`$. Define

```math
\begin{aligned}
T(I)&=\max_{J\supseteq I}(|J|-|I|),\\ {}
A_s(I)&=\max\{|J|: |I\cap J|\ge sR\}.
\end{aligned}
```

Both maxima are over independent sets $`J`$. Use zero if the second family is empty. For each fixed $`s\ge0`$,

```math
\frac{|I|}{R}=w+o(1),\qquad
\frac{T(I)}{R}=B(w)+o(1),\qquad
\frac{A_s(I)}{R}=2w+C-s+o(1)
```

in probability and in mean absolute error. In addition, with probability tending to one **all** independent sets $`J`$ satisfy

```math
|J|-|I| \le |I\setminus J|+
3R(\log w-\log\log w+4).
```

Thus a fixed fractional increase in size requires deleting a comparable fraction of the sample. Since $`A_0=\alpha(G)`$, every maximum set has overlap $`o(R)`$ with the sample with high probability. Indeed, any fixed positive $`s`$ costs $`sR+o(R)`$ in the largest attainable size. At the other extreme the largest **addition** without deletions has mean asymptotic to $`2R\log w`$.

Writing $`m=\mathbb E|I|`$ and $`a=\alpha(G)`$, we have $`a/m\to2`$ and $`\log(|V(G)|/a)\sim w`$. Hence

```math
\frac{\mathbb E T(I)}{m}\sim
2\frac{\log\log(|V(G)|/a)}{\log(|V(G)|/a)}.
```

Compare the guaranteed lower bound in [the local argument](RATIO.md#simultaneous-local-improvements), whose leading coefficient is $`\log 2`$. The optimal coefficient is left open.

## A joint graph and sample

For integers $`d`$ tending to infinity set $`g=\lceil\log d\rceil`$, $`R=d^{4g}`$, $`n=dR`$ and $`p=1/R`$. Give a pair $`(G,I)`$ with $`I`$ independent in $`G`$ mass proportional to the probability of $`G`$ in $`G(n,p)`$. Thus given the graph, the sample is uniform. Given the set $`I`$, edges inside it are absent and all other edges are independent with probability $`p`$. The graph marginal is biased by the number of independent sets. We only need existence of deterministic graphs.

The law of $`k=|I|`$ is proportional to

```math
b_k=\binom nk(1-1/R)^{\binom{k}{2}}.
```

Write $`t=k/R`$. For every fixed $`\eta>0`$ we have $`\Pr(|t-w|>\eta)\le \exp(-c_\eta R)`$ for some $`c_\eta>0`$ and all sufficiently large $`d`$. Indeed, putting $`F(t)=t(1+\log(d/t))-t^2/2`$ with $`F(0)=0`$, we have

```math
\log b_k\le R F(t)+t/2.
```

Also $`\log b_{\lfloor wR\rfloor}=R F(w)+o(R)`$ by Stirling's formula. Replacing the falling factorial by $`n^k`$ costs $`O(k^2/n)`$ in its logarithm here, and linearizing the log of the edge factor costs $`O(k^2/R^2)`$. Both are $`o(R)`$. The maximum is at $`w`$, with $`F''(t)=-1-1/t`$ for $`t>0`$. Sum the upper bound using $`F(t)\le F(w)-(t-w)^2/2`$, $`t\le d`$ and $`\log(n+1)=o(R)`$.

## Keeping a prescribed subset

We use [Frieze's independence number theorem](https://www.math.cmu.edu/~af1p/Texfiles/indgnp.pdf#page=1). In $`G(N,1/R)`$ with $`D=N/R\to\infty`$ and $`R\to\infty`$, it gives $`\alpha/R=B(D)+o(1)`$ in probability. For each fixed error tolerance $`\eta>0`$ the failure probability is at most $`2\exp(-c_\eta R^2/N)`$ in the ranges below. To see this, expose edges in independent groups according to their lower-numbered endpoint. Changing a group changes the independence number by at most one, since deleting that endpoint makes the graphs identical. Bounded differences give concentration about the mean. As $`R^2/N\ge R/d\to\infty`$, this and Frieze's theorem place the mean within $`\eta R/2`$ of $`R B(D)`$, and another use of the same tail bound suffices. The conclusion is uniform in our ranges, since any violating subsequence would still satisfy the hypotheses of the theorem.

Condition on $`I`$ and fix $`r`$ of its vertices. The number $`N`$ of vertices outside the sample with no edge to these $`r`$ is binomial with parameters $`n-k`$ and $`(1-1/R)^r`$. Given those vertices, the graph they induce is $`G(N,1/R)`$. The sum of $`r`$ and the independence number of this graph is the largest size using exactly the prescribed vertices of $`I`$.

For $`r=\lceil sR\rceil`$ and fixed $`s`$, we get $`N/R=(1+o(1))d e^{-s}`$ in probability and

```math
r/R+B(N/R)=2w+C-s+o(1),
```

using $`\log d=w+\log w`$. This gives the lower estimate for $`A_s`$, choosing the first $`r`$ vertices of the sample in label order. For $`r=k`$, the mean of $`N/R`$ is

```math
(d-t)(1-1/R)^k=(1+o(1))w e^{w-t}
```

when $`|t-w|\le1`$. The independence number now equals $`T(I)`$. We obtain both estimates for $`T(I)`$ since $`t-w\to0`$ in probability. For every fixed tolerance the failure probabilities in these deductions are at most $`\exp(-cR/d)`$ for an appropriate positive constant. Indeed, first take a sufficiently small fixed tolerance on $`t-w`$, then apply binomial concentration with a sufficiently small fixed relative error for $`N`$, and finally the amplified Frieze estimate. The binomial means in use are at least of order $`wR`$.

## Choosing which vertices to retain

Still condition on $`I`$, now with $`|t-w|\le1`$. For an independent set $`J`$ put

```math
b=|J\cap I|/R,\qquad h=t-b,\qquad u=|J\setminus I|/R.
```

For given $`b,u`$ the expected number of possibilities is

```math
\binom{k}{bR}\binom{n-k}{uR}
 (1-1/R)^{buR^2+\binom{uR}{2}}.
```

For $`u>0`$ the logarithm divided by $`uR`$ is at most

```math
\frac{z}{u}\log\frac{et}{z}
+\log\frac{ew}{u}+w-b-\frac{u}{2}+\frac{1}{2R},
```

where $`z`$ can be either $`b`$ or $`h`$, with the first term zero at $`z=0`$. This uses the two forms of the first binomial coefficient and $`d=w e^w`$.

Fix $`s\ge0`$ and $`\eta>0`$. Suppose $`b\ge s`$ and $`b+u\ge 2w+C-s+\eta`$. Then $`u\ge w/2`$ for large $`d`$ and

```math
w-b-u/2\le -(C+b-s+\eta)/2.
```

With $`z=b`$ the first log term including its prefactor is at most $`t/u\le3`$, and the second is at most $`1+\log2`$. Thus for $`b\ge s+20`$ we have a strictly negative constant upper bound. For $`b\in[s,s+20]`$, we have $`u\ge 2w-O_s(1)`$, so the first term is $`o(1)`$ and the second at most $`1-\log 2+o(1)=C/2+o(1)`$. The whole bound is at most $`-\eta/2+o(1)`$. Summing over at most $`(n+1)^2`$ choices excludes any such $`J`$ except with probability $`\exp(-\Omega_{s,\eta}(wR))`$. This is the upper estimate for $`A_s`$.

For the simultaneous exchange bound, put $`L=\log w`$. Suppose $`u\ge 2h+3(L-\log L+4)`$. In particular $`u\ge L`$. Take $`z=h`$ and $`y=h/u\le1/2`$. The sum of the two logarithmic terms including their prefactors is

```math
(1+y)\log(ew/u)+y\log(t/w)-y\log y
\le \tfrac32(1+L-\log L)+\tfrac12\log 2+1/e,
```

using continuity at zero. But $`w-b-u/2=w-t+h-u/2\le1-\tfrac32(L-\log L+4)`$. Thus the normalized log bound is below $`-1`$ for large $`d`$. Summing as before gives the simultaneous claim since $`(|J|-|I|)/R=u-h`$.

## Passing to large girth and fixing a graph

All the estimates for a fixed finite list of $`s`$ and any fixed positive tolerance have failure probability at most $`\exp(-cR/d)`$ under the joint law. We condition on girth greater than $`g`$. For **each** fixed $`I`$, absence of any given cycle of length $`\ell`$ has probability at least $`1-p^\ell`$. The absence events are decreasing in the independent edge variables, hence positively correlated by the Harris inequality. This follows also by induction on the number of variables, conditioning on the last bit and observing that the two conditional expectations of decreasing functions vary in the same direction. The probability of our conditioning event is at least

```math
\prod_{\ell=3}^g(1-p^\ell)^{n^\ell}
\ge \exp\left(-2\sum_{\ell=3}^g d^\ell\right)
\ge \exp(-4d^g).
```

Since $`d^g=o(R/d)`$, all failure probabilities above remain at most $`\exp(-c'R/d)`$ for some $`c'>0`$.

We check near regularity separately because the elementary vertex degree tails need not survive division by this probability. Given $`I`$ with $`|t-w|\le1`$, the unconditioned degree of any vertex is binomial with mean between $`d-t-1/R`$ and $`d`$. The upper tail beyond $`d+d^{2/3}`$ can only decrease upon conditioning on girth, by the same monotonicity inequality. It is at most $`\exp(-\Omega(d^{1/3}))`$ per vertex. Thus with high probability the maximum degree is at most $`2d`$, since $`\log n=O((\log d)^2)`$.

For the lower tail at $`v`$, expose the graph off $`v`$ first. Restrict to exposures of girth greater than $`g`$ and maximum degree at most $`2d`$. Under the unconditioned product law for the remaining edges, the probability of creating a forbidden cycle through $`v`$ is at most

```math
n(2d)^g p^2=o(1).
```

Indeed, two new neighbors must be joined by a path of length at most $`g-2`$, and there are at most $`n(2d)^g`$ candidate pairs. Conditioning the remaining edges on avoiding such cycles costs a factor of at most two. Hence the probability of degree below $`d-d^{2/3}`$ on these exposures is at most $`2\exp(-\Omega(d^{1/3}))`$. If any vertex violates the lower bound while the full maximum degree is at most $`2d`$, its exposure was among those considered. The union bound proves the claim.

Finally, girth is a property of the graph alone, so conditional on a graph the law of $`I`$ is still uniform. For integer $`j\ge1`$, take tolerance $`1/j`$ and the grid $`s=i/j`$ for integers $`0\le i\le j^2`$. Choose $`d`$ sufficiently large, increasing with $`j`$, that a graph of the stated degrees and girth exists for which the uniform sample violates any of the estimates with probability at most $`1/(jd)`$. This follows by Markov's inequality from the exponential bounds and the high probability degree event. Fix this graph. All normalized sizes are at most $`d`$, so exceptional samples also contribute $`o(1)`$ in mean absolute error. Monotonicity of $`A_s`$ between grid points gives the assertion at every fixed $`s`$ on the same sequence.

## Relation to earlier work

[Coja-Oghlan and Efthymiou, Theorems 3 and 4 and Section 7](https://arxiv.org/pdf/1007.1378v3#page=3) study expansion, allowing deletion of part of a sample of **prescribed size** in a random graph. Their planted first-moment bound is the antecedent of the pair count here. Their Theorem 4 assumes sizes above $`n\log d/d`$. Here averaging over all sizes puts the sample near $`n W(d)/d`$, below that threshold. We keep the terms of order $`n/d`$ in the extension and fixed-overlap estimates, and condition to obtain deterministic graphs of growing girth. The [audit](RATIO-AUDIT.md) records the checks and limitations.
