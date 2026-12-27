# Passing to a support with an extremal compact piece

Write $`\bar\sigma`$ for the infimum of sufficient planar thresholds in [Definition 1.2 of De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=2). Fix $`1<c<2`$. Call a nonempty closed planar support $`X=\mathrm{spt}\,\mu`$ with a Radon measure admissible if

```math
\mu(B(x,r))\ge cr,\qquad \mu(E)\le\mathrm{diam}\,E
```

for all $`x\in X`$, $`r>0`$ and bounded Borel sets $`E`$. In the first inequality the balls are open. Every admissible support is unbounded.

We use the separated-measure setup of [Farag, Proposition 10](https://ems.press/content/serial-article-files/38009#page=6). We first explain how to retain the parameter and then select compact pieces of the support.

## The parameter in the separated model

If $`\bar\sigma\ge c/2`$, there is an admissible measure whose support is the disjoint union of two closed sets at distance one, with closest points $`0,e=(1,0)`$.

In fact take $`1/2<s_n<c/2`$ increasing to $`c/2`$. By [Definition 6.4 and Proposition 6.5](https://arxiv.org/pdf/2404.17536v2#page=18), the compact pair condition fails for every $`s_n`$. Take leakage $`1/n`$, and given the radius range $`\lambda_n`$ choose the gap less than $`\lambda_n/n`$. Normalize lengths and masses by this gap and arrange the two closest points as stated. We obtain measures $`\mu_n`$ with the diameter bound and two compact sets $`A_n,B_n`$ at distance one, such that at their points the lower ball bound holds with $`2s_n`$ up to radius $`n`$. For $`R>1`$,

```math
\mu_n(B(0,R)\setminus (A_n\cup B_n))\le R/n.
```

Take a common subsequence on which $`\mu_n`$ converges vaguely and the distance functions of the two sets converge uniformly on compact sets. The former follows by uniform bounds on masses of bounded balls and the latter by the Lipschitz bound and the fixed closest points. A limit distance function is the distance to its zero set. Indeed one inequality is the Lipschitz bound, and for the other take a limit of nearest points, which stay bounded for a fixed argument. Write $`A,B`$ for the two zero sets. They still have distance one and contain the prescribed closest points.

The leakage bound shows the limit $`\mu`$ is supported on $`A\cup B`$ by testing relatively compact open balls with closure outside that union. The diameter upper bound passes first to relatively compact open sets by lower semicontinuity of their mass and then to bounded Borel sets by taking open neighbourhoods. For $`x\in A\cup B`$ choose approximating points $`x_n\in A_n\cup B_n`$. For $`0<t<u<r`$ the compact ball $`\overline B(x,u)`$ contains $`B(x_n,t)`$ eventually. Upper semicontinuity on this compact set gives $`\mu(B(x,r))\ge ct`$. Let $`t`$ increase to $`r`$. In particular the support is exactly $`A\cup B`$.

## Compact pieces and their gaps

For a nonempty compact relatively open subset $`C`$ put $`g(C)=\mathrm{dist}(C,X\setminus C)`$. This positive distance is attained. For a disconnected admissible support put

```math
\beta(\mu)=\inf_C \mu(C)/g(C).
```

Suppose now $`c>2/\sqrt3`$ and at least one disconnected model exists. These pieces exist by the [component argument](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/components.md), so $`c\le\beta(\mu)<\infty`$ by the ball lower bound. The quantity is invariant under isometries and simultaneous dilation of space and mass.

Consider a sequence of admissible measures normalized at a gap, so each support has a closed partition at distance one with closest points $`0,e`$. The preceding compactness argument, with no leakage, gives a disconnected admissible limit along a subsequence. For each compact relatively open $`C`$ of the limit there are such pieces $`C_n`$ with

```math
\mu_n(C_n)\to\mu(C),\qquad g(C_n)\to g(C).
\tag{1}
```

Indeed intersect the supports with the $`g(C)/3`$ neighbourhood of $`C`$. Eventually there are no support points near the boundary of this bounded neighbourhood because the limit support misses a whole collar. The intersections are compact and relatively open, converge in Hausdorff distance to $`C`$, and have convergent masses by vague convergence, since the boundary has zero limit mass. Approximating a closest pair gives the upper limit for their gaps. Conversely, minimizing pairs are bounded by that comparison, and any limit is a pair in the two required parts of the limit support, giving the lower limit.

It follows that

```math
\beta(\mu)\ge\limsup_n\beta(\mu_n)
```

along any such converging subsequence. In particular the supremum $`B(c)`$ of $`\beta`$ over all disconnected admissible models is **finite and attained**. Otherwise take a maximizing sequence, normalize each at any compact piece and use the finite limit bound.

## Attainment at both levels

There is a maximizing model which also contains a piece $`C`$ with $`g(C)=1`$ and $`\mu(C)=B(c)`$. To see this, take near-minimizing pieces in a maximizing model and normalize each at a closest pair to its complement, with $`0`$ on the compact side. Write $`M_n`$ for the normalized mass of the piece, so $`M_n\to B(c)`$.

Eventually each normalized piece is connected by chains of steps shorter than $`3/4`$. Indeed distinct classes are compact relatively open subsets of the normalized support, each with gap at least $`3/4`$. Two such classes would already have combined mass at least $`3B(c)/2`$. A maximal $`1/2`$-separated net in the piece has at most $`4M_n/c`$ points by the disjoint balls of radius $`1/4`$. It is connected by steps at most $`7/4`$, by replacing each chain point with a net point. This bounds the piece diameter uniformly.

Pass to a convergent subsequence of the models, keeping track of the compact side and its complement as the two parts. The compact side now has a bounded limit with gap one and its mass converges to $`B(c)`$, by the same collar argument as in (1). The limit still has $`\beta=B(c)`$. In this model the minimizing piece admits chains with steps shorter than $`t`$ for each $`t>1/2`$, by applying the two-class argument again for $`1/2<t<1`$.

## A uniform local consequence

For every $`\varepsilon>0`$ there exists $`K=K(c,\varepsilon)>1`$ with the following property. In every admissible support normalized at a gap with closest points $`0,e`$, there is a compact relatively open piece $`C\subset B(0,K)`$ with

```math
K^{-1}\le g(C)\le K,\qquad \mu(C)/g(C)<B(c)+\varepsilon.
```

Otherwise take a sequence of counterexamples for $`K\to\infty`$. The disconnected limit has a piece with ratio below $`B(c)+\varepsilon/2`$ by the definition of the infimum. The approximating pieces in (1) contradict the choice of the sequence.

This is conditional on existence of disconnected models. It gives no numerical upper bound for $`B(c)`$ and no converse to the compact-pair reduction.
