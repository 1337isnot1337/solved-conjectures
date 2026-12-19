# Power gaps between protected intervals

This strengthens the [interval construction](interval.md) in [issue 1713](https://github.com/1337isnot1337/solved-conjectures/issues/1713). The old construction permits an unspecified wait before the next interval. Here the next endpoint is comparable to the fourth power of the current one, and additional terms control gaps throughout the wait.

**Partial theorem.** There exists an infinite Sidon set $A$ of nonnegative integers such that

* for every sufficiently large integer $x$, the interval $[x-x^{0.65},x]$ meets $3A$,
* $3A$ has upper asymptotic density one and positive lower logarithmic density,
* for each $b\in A$ there are arbitrarily large $N$ with

```math
[N^{1-\delta},N]\cap\mathbb Z\subseteq 3A,
\qquad N\in 4A\setminus 4(A\setminus\{b\}),
\qquad \delta=10^{-7}.
```

Thus deleting any one element also loses infinitely many represented integers at order three. Take $N-a$ for a fixed $a\in A$ different from $b$. Sums have the indicated length and allow repetitions. This does not give cofiniteness of $3A$, the remaining requirement for simultaneous minimality at three and four.

## Enlarging the forbidden lists

We use the [selection lemma and its proof](blocks.md) with the same graph, labels, $B,J,\tau$, square prime power $q$ of characteristic at least seven, and modulus $M=q^4+q^3+q^2+q+1$. Lists below are sets of nonzero residues. Write

```math
w(V)=\sum_{d\in V}\gcd(d,M).
```

Use three nested lists $D\subseteq V_2\subseteq V_1$, with $D=-D$, satisfying

```math
|D|=O(q^{0.48}),\quad w(D)\le q^{0.484},\quad
|V_2|=O(q^{0.96}),\quad w(V_1)\le q^{1.6}.
```

The same selection is possible with these conclusions.

1. The triangle and four-cycle conclusions hold. No signed sum of three, two or one edge lengths modulo $M$ hits $D,V_2,V_1$, respectively.
2. Every $\lambda d$ for $d\in V_1$ is nonshort. For $\tau M\le n\le 2.3M$ outside $D$ modulo $M$, if $\lambda n$ is nonshort or $n\le M$, then $`n\in3(U\cup\{0\})`$. Also $M\in3U$.

Here and below nonshort means outside the [differences of two projective labels](labels.md), including zero among those differences. We give the changes to the probability estimates. Constants in the size bounds can be any fixed constants.

### Potential violations

In the block partition require at most $q^{0.505}$ internal edges in total. This follows by Markov's inequality from the same expectation $O(B\sqrt q)$. All other partition conditions are unchanged.

For a uniform unit $\lambda$ the probability that $\lambda d$ hits a specified residue is at most $\gcd(d,M)/\varphi(M)$. Since $M$ is odd, with probability tending to one no $\lambda d$ for $d\in V_1$ is short or twice a short value. The union bound costs $O(q^{2+1.6-4+o(1)})$. In particular this handles one edge for every final permutation.

For two edges fix such a unit and a target $g=\lambda d$ with $d\in V_2$. Writing $g$ as two positive labels minus two negative ones gives disjoint positive and negative lists by nonshortness. Their multisets are unique by cross multiplication and [degree-four uniqueness](labels.md). Both cannot be doubled since then $g$ is twice a short value. Thus four distinct endpoints have $O(1)$ possible ordered labelings, as do three distinct endpoints. In the latter case the two edges share a vertex. There are $O(q^3)$ choices of disjoint edges and $O(q^2)$ choices of incident edges. Allow all possible endpoint slots in the respective blocks, as in the selection proof. The union bound for any possible violation costs

```math
O\big(q^{0.96} B^4(q^3q^{-4}+q^2q^{-3})\big)=o(1).
```

For three edges use the random unit bound before conditioning on the unit. The tests with an internal edge or a block shared between edges cost at most

```math
O\big((q^{3.505}B^6+q^{3.5}B^7)q^{0.484-4+o(1)}\big)=o(1).
```

These estimates may be combined by a union bound. The remaining tests use six different blocks and can be estimated for each fixed unit with the stated nonshort properties, without conditioning the permutation on any previous tests.

### Incidence and survival

The [conditional incidence estimate](blocks.md#bounded-incidence) for a specified block and up to five already exposed slots is now

```math
O(|D|B^{12}q^{-1/2})=O(q^{-0.008}).
```

Use a sunflower with 1000 petals instead of 20. The bound $O(q^6(Cq^{-0.008})^{1000})$ tends to zero. For a given six-slot set there are still only boundedly many realized specifications. The edges and signs determine the target, and a pair of blocks contains boundedly many edges. This proves the required constant incidence bound.

For nonshort successes let $s=n/M$. The same two windows of the [arc estimate](arcs.md) work up to $s=2.3$. Indeed the third required difference lies between $(1/3-1/20)s$ and $(1/3+1/20)s$, hence strictly between zero and $0.89$. Each orientation still has conditional probability bounded below. The same second moment and permutation concentration argument therefore supplies $\gg\sqrt q/J$ block-disjoint successes uniformly over these targets.

In [removing affected blocks](blocks.md#removing-affected-blocks), the first expected count of success and violation pairs is now $O(|D|B^{12})=O(q^{0.492})$. The count using an extra third vertex within the same nine slots is $O(|D|q^{-1/2})$. For the identical six tested slots, equal signs or their reversal are excluded by $n\notin D$ modulo $M$ and symmetry. Otherwise twice one difference is prescribed for each sign pattern and target in $D$. This costs $O(|D|)$ disjoint successes by label uniqueness.

For the first two counts take ordered lists of 2000 pairs with disjoint block unions. The same conditional estimates after excluding previously used blocks bound their expected number by $(Cq^{0.492})^{2000}$. A disjoint family of size $q^{0.496}$ would give $\gg q^{0.496\cdot2000}$ lists. The union bound over $O(q^4)$ targets tends to zero. Bounded incidence thus costs only $O(q^{0.496}+|D|)=o(\sqrt q/J)$ successes. The path families for short values and the within-block assignment are unchanged, since each block still has only constantly many prohibited placements. This proves the enlarged selection lemma.

## A supply of separated pair sums

Call a dyadic block $[Y,2Y)$ good for a set if it supplies at least $cY^{0.24}$ unordered pair sums of elements in that block, at mutual distances at least $Y^{0.66}$. Here $Y$ is a power of two and $c>0$ is a sufficiently small absolute constant.

Suppose our current Sidon set $F\subseteq[0,H]$ has size at most $H^{0.38}$. We use $M\asymp H^4$ chosen below. Independently include each integer $z$ in

```math
[2.1H,M/16]
```

in a set $T$ with probability $z^{-0.88}$. With probability tending to one all the following hold.

* $|T|=O(M^{0.12})$, and every full dyadic block in the sampling interval is good for $T$.
* $F\cup T$ is Sidon.
* Provided $F$ has a good block with $H/1024\le Y\le H/512$, for every integer $2.2H\le x\le M/16$ the interval $[x-x^{0.65},x]$ meets $3(F\cup T)$.

For the first assertion, the total and individual block counts satisfy the required upper and lower bounds by the Bernoulli concentration inequalities, with means of orders $M^{0.12}$ and $Y^{0.12}$ respectively. In one block, consider different unordered pairs with sums at distance less than $Y^{0.66}$. For $r$ distinct entries, $2\le r\le4$, the expected number of such comparisons is

```math
O(Y^{r-1+0.66-0.88r})=O(Y^{0.14}).
```

Indeed some entry has a nonzero coefficient, hence only $O(Y^{0.66})$ choices given the others. By Markov's inequality we may discard a pair from every such comparison and still retain the required number, except with probability $O(Y^{-0.10})$. The dyadic sum of the failure probabilities tends to zero.

For Sidon uniqueness cancel common entries in a putative collision. A single occurrence from $T$ is impossible since it exceeds $2H$. If the same entry from $T$ occurs twice and there is no other entry from $T$, both occurrences must be on the same side, again impossible. For $r\ge2$ distinct entries from $T$ let the largest lie in $[W,2W)$. It is determined by the remaining entries, since its coefficient is nonzero. The other random entries have total sampling mass $O(W^{0.12})$ each. Thus even with repeated terms the expected number of collisions at this scale is at most a constant times

```math
\sum_{r=2}^4 W^{-0.88+0.12(r-1)}H^{0.38(4-r)}.
```

The largest exponent on replacing $H$ by $W$ is $-0.12$. The dyadic sum tends to zero.

For the last assertion, when $x\le2048H$ use the given block of $F$. Otherwise take a dyadic block with $x/512\le Y\le x/256$, fully inside the sampling interval. In both cases $Y\asymp x$ with absolute constants. First expose just this block. If good, take its separated pair sums $s$. The intervals

```math
[x-s-x^{0.65},x-s]
```

are disjoint for sufficiently large $H$, since $Y^{0.66}/x^{0.65}$ tends uniformly to infinity. They are in the sampling interval above the exposed block, since $s\le4Y\le x/64$ and $x\ge2.2H$ (for the old block use $4Y\le H/128$). The unexposed independent choices miss them all with probability at most

```math
\exp(-c' x^{0.24+0.65-0.88})=\exp(-c' x^{0.01})
```

for an absolute $c'\gt0$. Sum the probabilities of a good chosen block and a miss over $x$, and add the probability of any bad new block. This proves the assertions simultaneously, without conditioning on the Sidon event.

## Choosing the field and the lifts

Suppose $b\in F$ and $0\le b\le\log H$. Put $E_0=F-b$. Choose a prime $t\in[\sqrt H,2\sqrt H]$, set $q=t^2$, and use $M$ as above. We can arrange

```math
\sum_{e\in E_0\setminus\{0\}}\gcd(e,M)\le H^{0.42}.
```

Indeed for every $d\ge1$ the polynomial $M=t^8+t^6+t^4+t^2+1$ has at most $8^{\omega(d)}$ roots modulo $d$, with $\omega$ counting distinct prime factors. Away from 2 and 5 this follows by simple roots of $t^{10}-1$ and lifting. There are no roots at 2. At 5 the roots satisfy $t^2\equiv1$ and substitution gives $M\equiv5\pmod{25}$, so none lifts. By the prime number theorem, for uniform prime $t$ in this interval and $d\le H$ the probability that $d\mid M$ is at most

```math
H^{o(1)}(d^{-1}+H^{-1/2}).
```

Here and below we use the elementary divisor bound $\tau_0(n)=n^{o(1)}$ for the number of positive divisors, also bounding $8^{\omega(n)}$ by $\tau_0(n)^3$. The chance that any nonzero old offset shares a divisor greater than $\sqrt H$ with $M$ is $O(H^{0.38-1/2+o(1)})$. The expected sum, over those offsets, of their common divisors with $M$ up to $\sqrt H$ is at most $H^{0.38+o(1)}$, by summing $d$ times the probability over divisors of each offset. Markov's inequality suffices.

Fix this choice and sample $T$ as above. Start the [ordinary lift construction](interval.md#the-old-elements-and-their-complements) with $E=(F\cup T)-b$ containing zero. Only the small offsets through $b$ need special treatment. Use the following independent uniform integer choices.

1. For each $0\lt|d|\le b$ with $-d\notin E$ add $p_d,r_d,M+d-p_d-r_d$, with the two variables in $[q^2,2q^2]$.
2. For each nonzero $e$ of $E$ and each $p_d,r_d$ add $u_e,M-e-u_e$ with $u_e\in[M/4,M/3]$.

Write $L$ for this whole set. Every addition to $E$ lies in $(H,M)$ for large $H$. We claim that with probability tending to one $L$ is Sidon and $`M\notin4(L\setminus\{0\})`$.

First condition on a successful $T$. The initial claims hold as $\max E\le M/16$. Check pair collisions and forbidden four-sums upon each addition, as formal equations in the independent variables. For step 1 the coefficients of $p_d,r_d$ can both balance only with equal net multiplicities on all three terms. This gives cancellation in a pair equality or, for a four-sum using them, requires $-d$, absent among old terms and distinct from all earlier additions.

In step 2 a pair collision balancing the newest $u_e$ needs an earlier pair with sum $M-e$. Earlier complement variables would have to occur in their own pairs, giving $M-f$ for $f\ne e$. Without them one needs a term $M+d-p_d-r_d$, since all other terms are at most $M/16$ and two such large terms are too large. Balancing its two variables requires $e$ and the remaining summand to be $p_d,r_d$ in some order, forcing $d=0$. In a forbidden four-sum, using a complement pair once requires a pair of nonzero earlier terms summing to $e$, contradicting uniqueness at $e+0$. Using it twice requires $M=2e$. These arguments also apply to negative old $e$. Thus no first failure is a formal identity. The probability of any remaining nontrivial linear equation is $O(q^{-2})$ by fixing all but one variable. There are $O(q^{4\cdot0.48})$ tests including repeated terms, giving $o(1)$ in total.

### Cost of the lists

Take $D$ to be the nonzero residues of $\pm L$, enlarge it to $V_2$ with all nonzero signed sums of two elements of $L$, and enlarge this to $V_1$ with the nonzero signed sums of three elements and the integers 1 through $H$. When forming the lists discard zero modulo $M$. The cardinality bounds for $D,V_2$ follow immediately.

For any interval of length $Z$ and a uniform integer $v$ there, an affine form $av+c_0$ with $1\le |a|\le 3$ satisfies

```math
\mathbb E\big[\gcd(av+c_0,M)\,\mathbf 1_{M\nmid av+c_0}\big]
\le O(\tau_0(M)(1+M/Z)).
```

This follows by summing $d$ over divisors $d\mid M$ with the congruence of probability $O(1/d+1/Z)$. For $v$ itself in $[Z,2Z]$, or $v-b$ there with $b\le\log H$ and $Z\ge H$, the same bound with $1$ replacing $M/Z$ holds by restricting to divisors at most $3Z$. This latter estimate applies as well to $p_d+r_d-d$ on fixing $r_d$, with divisors at most $5q^2$.

Consequently the expected contribution to $w(D)$ from $T-b$ and its negatives is $O(M^{0.12+o(1)})$ by dyadic summation with the sampling probabilities. Each of the first-step lifts has expected gcd cost $q^{o(1)}$ by its small offset. Each second-step lift has the same bound conditional on the earlier terms, using $Z\asymp M$. We may restrict to $|T|=O(q^{0.48})$ when doing the latter estimates, since the size bound already holds with high probability. Together with the old-offset bound these give $w(D)\le q^{0.484}$ with high probability.

For $V_1$, first consider expressions with a nonzero coefficient on some $u_e$. With $T$ and the first-step choices fixed, their total expected cost on the size event is $O(q^{1.44+o(1)})$. If all such coefficients vanish, the corresponding pairs reduce modulo $M$ to $-e$. The remaining expressions are signed sums of at most three old offsets, sampled offsets $z-b$, and first-step lifts. When a sampled offset remains with nonzero coefficient, fix the other distinct sampled integers and the first-step variables. On each dyadic block of possible $z$, divisors larger than the block length might now contribute. We address this case below.

Expand the first-step lifts modulo $M$ as well, cancel coefficients and group by the largest scale $W$ of a variable with nonzero coefficient. Give $p_d,r_d$ scale $q^2$ and each sampled integer its dyadic scale. A canceled variable needs no sampling condition for this upper bound. With no variables the residual lies in $[-3H,3H]$, and all nonzero integers there together cost $O(H\tau_0(M))$ by divisor summation. Otherwise the absolute value of the expanded expression is $O(W)$ since $W\ge H$. Sum over the largest variable last, restricting divisors to $O(W)$. For a first-step variable this costs $O(\tau_0(M))$ in expectation. For a sampled variable it costs $O(W^{0.12}\tau_0(M))$ after multiplying the sum over the block by $O(W^{-0.88})$. Distinct sampled variables use independent probabilities. The other positions cost at most $O(q^{0.48})$ each by summing their sampling masses or counting their old choices. More explicitly, each of the at most three positions selects an old offset, a sampled offset, or one of $O(\log H)$ first-step expressions. For fixed position types and coincidences, distinct sampled integers contribute a factor at most $O(M^{0.12})$ each, including one summed last if applicable. Terms in which a sampled offset cancels can simply omit that choice. Summing the scales and types therefore costs at most $q^{1.44+o(1)}$ in expectation. This also handles the extra interval through $H$. Markov's inequality gives $w(V_1)\le q^{1.6}$ with high probability.

## Completing and iterating a stage

Take a simultaneous good choice, apply the enlarged selection lemma, and form $A'=b+(L\cup U)$. The exclusion of short values on 1 through $H$ ensures every edge length exceeds $H$. The [cycle argument](interval.md#adding-the-graph-differences) gives Sidon uniqueness modulo $M$ for $`U\cup\{0\}`$ and excludes a four-sum at zero from $U$. In a mixed pair collision or forbidden four-sum with a nonzero contribution modulo $M$ from $L$, use $D,V_2,V_1$ for three, two, one graph terms respectively. For zero contribution, one graph term cannot vanish, and two cannot sum to zero or be equal unless they cancel in the pair comparison. With three graph terms, the only possible remaining term is zero since $L\subset(-M,M)$. It is excluded in the forbidden four-sum and already covered by graph Sidon uniqueness in the pair comparison. Thus $A'$ is Sidon and, putting $N=M+4b$, we have

```math
A'\cap[0,H]=F,\qquad A'\subseteq[0,N],\qquad
N\in4A'\setminus4(A'\setminus\{b\}).
```

The positive representation uses a graph triangle and the mark.

For exact coverage we check all lifts in $[\tau M,M+b]$. The integer $M$ uses a triangle. For $0\lt|d|\le b$, the value $M+d$ uses the step 1 triple or the step 2 pair for $-d$, padded by zero. All these nonzero offsets are nonshort after multiplying by $\lambda$. For other exceptions in $D$ only lifts in $[\tau M,M)$ matter. A positive member $e$ of $L$ in this interval represents itself with two zeros. For the opposite residue we need $M-e$. This is supplied by step 2 with zero padding for original positive entries and $p_d,r_d$. For either member of a step 2 pair, use the other and its index with zero padding. For $e=M+d-p_d-r_d$ the opposite lift is below $\tau M$. Negative members have magnitude at most $b$ and were handled above. The selection lemma covers everything else. Translating gives the claimed interval through $N$, since $\tau M+3b\le N^{1-\delta}$ for large $H$.

The extension also prepares the next stage in three ways.

* Its size is $O(q^{3/2})\le N^{0.38}$ for large $H$.
* It has a good block with $N/1024\le Y\le N/512$ by the sampling assertion, since such a dyadic block lies in $[2.1H,M/16]$ and the sampled integers are retained after translating back.
* At most $O(\sqrt N)$ integers in $[N,2.2N]$ are missing from $3A'$. Indeed subtract $3b$ and use the selection lemma through $2.3M$. There are at most $O(q^2+|D|)$ exceptions per turn, from short differences and forbidden residues.

Start with $`F=\{0\}`$ at a sufficiently large cutoff, skipping the sampling assertion requiring an incoming good block at the first stage. Always take $H$ at the next stage to be the preceding $N$. Choose the mark in stage $j$ by index $1+\nu_2(j)$ in increasing order when present and at most $\log H$, and use zero otherwise. Here $\nu_2(j)$ is the exponent of two dividing $j$. Each fixed index eventually qualifies at every scheduled visit, since the cutoffs increase and the prefix stays fixed. The union $A$ is Sidon and later additions cannot change a protected sum.

After the first stage, consider $H\le x\le N$. Up to $2.2H$ the preceding stage gives the gap assertion by its $O(\sqrt H)$ exceptional count and coverage at $H$. Through $M/16$ use the sampling assertion. From there to $N$ the exact interval applies for large $H$. This proves the global gap estimate.

Finally $\log N=4\log H+O(1)$ at each stage. For $H\le X\le N$ the preceding exact interval alone contributes at least $\delta\log H-O(1)$ to the sum of reciprocals through $X$ in $3A$. Thus the lower logarithmic density is at least $\delta/4$. The exact intervals also give upper asymptotic density one.

**Scope and credit.** Written argument by OpenAI Codex for Cinna Davis, building on the linked projective construction and its proofs. No independent review, refereeing or Lean verification. The power gap bound allows unrepresented integers, so [Grekos's minimum](https://doi.org/10.5281/zenodo.8346384) at three and the remaining consecutive pair in the [Erdős–Nathanson question](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2) remain unresolved here.
