# A sharp bound when just the nonprogressions have a common point

This is a partial result on [Erdős problem 272](https://www.erdosproblems.com/272). An admissible family $`\mathcal F`$ consists of distinct subsets of $`[N]=\{1,\ldots,N\}`$ such that the intersection of every two distinct members is a nonempty arithmetic progression (AP). Singletons and pairs count as APs. Write

```math
n=N-1,\qquad Z=1+\binom N2,\qquad B=Z+\left\lfloor n/4\right\rfloor .
```

**Theorem.** Let $`N\ge16`$. Suppose $`\mathcal F`$ is admissible and has no common point. Each of the following conditions suffices for $`\lvert\mathcal F\rvert\le Z`$.

1. Some point belongs to every member that is not an AP.
2. The total number of nonprogressions and two-element members is at most $`2n`$.

The first bound is sharp. Take all pairs and triples through 1, together with $`[2,N]`$. Here every nonprogression contains 1. The family has no common point, and any two distinct members intersect in a singleton or a pair.

**Corollary.** For every $`N`$, the exact maximum is $`B`$ if there is a point missed by at most $`\lfloor n/4\rfloor`$ of the nonprogressions. In particular there is no restriction on the number or sizes of the nonprogressions through that point, nor on the sizes of any intersections.

The lower bound is [Szabó's construction as in Yang, §2](https://arxiv.org/pdf/2607.23004#page=3). We use [Yang, Theorems 1.1 and 1.4](https://arxiv.org/pdf/2607.23004#page=2) and [Albayrak](https://doi.org/10.5281/zenodo.24894954) for the known small sizes and the case in which the whole family has a common point. Suppose $`N\ge16`$ and there is no common point. Remove the allowed exceptional nonprogressions. Unless the remaining family has a common point, the theorem leaves room for all the deletions.

If the remaining family has a common point $`q`$, the $`j\ge1`$ original members missing $`q`$ are all deleted nonprogressions. Let $`L`$ be their intersection. To the family through $`q`$ we may add the singleton and at least $`n-\lvert L\rvert`$ missing pairs through it, since every original pair must meet all those $`j`$ members. By Yang it suffices that $`j\le1+n-\lvert L\rvert`$. Otherwise $`j\ge2`$ and $`\lvert L\rvert>1+3n/4`$, so $`L`$ contains adjacent points. The [common AP core lemma](CORE.md) with the interval from $`\min L`$ to $`\max L`$ gives a contradiction. Indeed every pairwise intersection of these $`j`$ members contains that interval, so the interval is in $`L`$ and the lemma gives $`j\le n-\lvert L\rvert`$.

## 1. Ingredients and outline

Call a nonprogression *crooked*. We may suppose the family has at least two members, so none is empty, and there is no singleton since there is no common point. Write $`C`$ for the number of crooked members and $`P`$ for the number of pairs.

We use [Wu's common AP core lemma](CORE.md), with a short proof included. We also use the AP inventory of [Szabó](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) in the form of [Wu, Lemma 3.1](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=6). For each step $`d`$ all AP members of that step lie in one residue class and contain a common point. They are intersecting intervals in that class. The class has at most $`1+\lfloor n/d\rfloor`$ points. On a chain of $`v\ge3`$ points the number of intervals of length at least three through a point is greatest at a middle point, with value $`\lfloor(v+1)^2/4\rfloor-3`$. Indeed for each length $`j`$ the maximum is $`\min(j,v+1-j)`$ there. Therefore the number of AP members of size at least three is at most

```math
R(n)=\sum_{d=1}^{\lfloor n/2\rfloor}
\left(\left\lfloor\frac{(\lfloor n/d\rfloor+2)^2}{4}\right\rfloor-3\right).
```

We first handle $`C+P\le2n`$ in §2. This also deals with pairs missing the point of the crooked members. After that reduction, the family outside the point consists of APs of size at least three. For APs crossing the point we use simultaneous residue restrictions (§4). When some AP lies to one side we use a count of pairs and intervals (§§5–8).

The proof builds on the small-member methods in [Wu's release](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/releases/tag/materials-v1). More precisely, see `research_sources/CLEAN_SMALL4000_V130_PROOF.md` §4 for a single divisibility restriction and `research_sources/CLEAN_OWNER_LEDGER_V82_PROOF.md` §§2–5 for high coordinates, the count with ordinary intervals and the primitive pair calculation. Our argument keeps the central endpoints, separates actual outside steps from rooted ones, and uses a different joint count with no boundary error. We also give a simultaneous divisibility argument with a correction for incomparable sets of prime powers. The proof here does not use the claimed large-$`N`$ thresholds.

All finite inequalities are checked in [anchor.cpp](anchor.cpp). The proofs of the reductions to those inequalities are below.

## 2. At most $`2n`$ crooked members and pairs

Assume there is a counterexample to the second assertion. If $`A`$ is the actual number of APs of length at least three, we have

```math
T=Z+1-2n\le A\le R(n).
```

For $`n\ge600`$ use $`\sum_{d\ge1}d^{-2}\lt1.645`$ and $`\sum_{d\le n}1/d\le1+\log n`$ to obtain

```math
R(n)\le (1.645/4)n^2+n(1+\log n)\lt Z-2n .
```

The strict inequality follows by dividing by $`n^2`$ and using monotonicity. For $`31\le n\lt600`$ the same exclusion $`R(n)+2n\le Z`$ is checked directly.

For $`15\le n\le30`$ and $`T\le R(n)`$ set $`e=R(n)-T`$ and take the largest $`j`$ with $`\binom{j+1}2\le e`$. Here $`2j\lt n`$ and $`n+1-j\ge3`$. **There is an ordinary interval member of length at least $`n+1-j`$.** Otherwise, at step one, omitting these lengths from the inventory costs $`\binom{j+2}2>e`$, by summing the maxima per length. Consequently every crooked member has AP or empty trace on some interval of length $`n+1-j`$, by trimming a long interval member.

Here is the coloring test in `sparse`. Work on $`[0,n]`$. Take all pairs and all crooked sets having such a trace on at least one of the $`j+1`$ intervals. For each single candidate or two candidates, compute the following bound on $`A`$. Keep all APs of size at least three meeting each candidate in a nonempty AP. For each step take the largest number of the retained APs of that step through a point. Sum these maxima. They bound $`A`$ by the common point at each step.

For each integer $`A\in[T,R(n)]`$ retain the vertices passing this test at level $`A`$. Join two if they meet in a nonempty AP and their joint bound is at least $`A`$. The actual crooked members and pairs must form a clique. First-fit coloring in order of decreasing degree, with ties broken by increasing binary mask, gives at most $`Z-A`$ colors in each case. This contradiction proves the second assertion.

## 3. Reduction to APs missing the point

Now assume all crooked members contain $`p`$, but $`\lvert\mathcal F\rvert>Z`$. By §2 we have $`C+P>2n`$.

For any member $`W`$ missing $`p`$, write $`a=\lvert W\rvert`$. Ordering its points arbitrarily and grouping crooked members by their first point of $`W`$ gives

```math
C\le K(a)=\sum_{i=1}^a(n-i)=an-\binom{a+1}2.
\tag{1}
```

The group at the $`i`$th point has a fixed pair, namely that point and $`p`$, and misses the $`i-1`$ earlier points. Apply the common AP core lemma on this reduced ground.

If an actual pair misses $`p`$, (1) gives $`C\le2n-3`$. This suffices for $`P\le3`$. Otherwise all pairs contain a single point $`q\ne p`$ because an intersecting family of pairs with no common point is a triangle. There are at most $`n-1`$ crooked members through $`q`$ by the common pair $`\{p,q\}`$. Those missing $`q`$ contain the other ends of all $`P`$ pairs. If there are at least two such members, they all contain the smallest AP containing those ends. This AP is forced by every pairwise intersection. The core lemma gives at most $`n+1-P`$ of them, a bound also true for zero or one since $`P\le n`$. Thus $`C+P\le2n`$ again.

We may now assume every actual pair contains $`p`$. Translate $`p`$ to zero. Call members containing zero *rooted* and members missing zero *avoiders*. Avoiders exist and are all APs of length at least three. For every avoider of size $`a`$ we have $`P\le a`$ and

```math
an-\binom a2+R(n)>Z. \tag{2}
```

Write $`a_0`$ for the least integer $`a\ge3`$ satisfying (2) and $`D`$ for the largest avoider step. We have $`D\le\lfloor n/(a_0-1)\rfloor`$. This upper bound is at most 22 for $`15\le n\lt600`$ by direct evaluation. For $`n\ge600`$ we have $`D\le13`$. Otherwise an avoider of step at least 14 would have $`a\le n/14+1`$, contradicting (2) by the estimate of §2.

For distinct nonzero $`x,y`$ let $`H(x,y)`$ be the AP from $`\min(0,x,y)`$ to $`\max(0,x,y)`$ of step $`\gcd(\lvert x\rvert,\lvert y\rvert)`$. A pair $`\{x,y\}`$ in a rooted member $`S`$ is called *intrinsic* if $`H(x,y)\nsubseteq S`$. It occurs in no other rooted member, since an AP containing the three points contains this hull. Every crooked member has such a pair. Indeed, combine a point of smallest nonzero absolute value with every other point. If all the hulls are present, the gcds must equal that smallest absolute value, by minimality, and the hulls fill a single grid between the extremes.

## 4. When every avoider straddles zero

Reflect if necessary so the ground is $`[-m,M]`$ with $`m+M=n`$ and $`m\le M`$. Each avoider has a negative and a positive point. In particular its step is at least two, and its residue is nonzero modulo its step.

The avoiders intersect pairwise. Hence their congruences have a common integer solution $`b`$ by the generalized Chinese remainder theorem. For each prime $`p`$ for which some avoider step contains a higher power of $`p`$ than divides $`b`$, put $`p^{1+v_p(b)}`$ into $`Q`$. These are pairwise coprime prime powers at most $`D`$, and every avoider step is divisible by at least one of them. For each $`q\in Q`$ there is an avoider all of whose points are nonmultiples of $`q`$. Thus every rooted member contains a nonmultiple of each $`q`$. Write $`q\mid d`$ in the usual sense, and let $`\mathcal D`$ be the set of all positive integers divisible by at least one member of $`Q`$. There is no rooted AP of step in $`\mathcal D`$.

### Reserving pairs at several moduli

Take any nonempty subset $`E\subseteq Q`$. Give each nonzero point $`x`$ the set of labels $`L(x)=\{q\in E:q\mid x\}`$. Reserve every pair of nonzero points with a common label. Let $`V`$ count these pairs and let $`U`$ count the reserved pairs whose label sets are incomparable under inclusion. If $`\lvert E\rvert\le2`$ take $`U=0`$, which agrees with this definition.

Assign one unreserved intrinsic pair to each crooked member whenever possible. **At most $`\lfloor U/3\rfloor`$ crooked members remain.** To prove this, consider such a remaining member $`S`$.

* There is no nonzero point in $`S`$ with empty label set. If there were, all hulls with that point would be present. Taking a point of absolute value the gcd in each successive hull preserves the empty label set. Combining with the coordinates in turn gives a signed gcd of all the points. Then the hulls with the two extremes fill the entire grid, a contradiction.
* No two label sets in $`S`$ are disjoint, as the corresponding pair would have a present hull and the gcd would have empty label set.
* The intersection of all the label sets in $`S\setminus\{0\}`$ is empty by the avoider witnesses. Thus there are at least three distinct inclusion-minimal label sets. For representatives of any two, their pair is intrinsic. Otherwise the gcd gives a label set equal to their intersection, strictly smaller than either.

Taking three representatives gives three distinct pairs counted by $`U`$, private to this member. This proves the bound. In particular one can reserve the whole union for two moduli without a loss.

The rooted APs of size at least three cost at most one place per unreserved pair left over, with at most

```math
\delta=\#\{d:2d\le m,\ d\notin\mathcal D\}
```

extra places. For details, work at each actual step $`d`$ in units of $`d`$. A pair of nonzero indices is primitive if their absolute values are coprime. Such pairs have physical gcd $`d`$ and so are unreserved. For APs of size at least four, [Yang's staircase lemma, Lemma 3.3](https://arxiv.org/pdf/2607.23004#page=5) bounds their count by the number of covered primitive pairs which do not form an AP triple with zero, plus one if both extents of the grid are at least two. Each rooted AP triple of this step uses its own primitive pair of the other kind. All these pairs are disjoint from the assigned intrinsic pairs and from the pools at other steps.

If $`I`$ is the number of avoiders, we have therefore shown

```math
\lvert\mathcal F\rvert\le P+I+\binom n2 -V+\lfloor U/3\rfloor+\delta . \tag{3}
```

### Checking the inequality

Every rooted pair must meet every avoider. The other end of the pair is congruent to $`b`$ modulo $`L=\mathrm{lcm}(D,Q)`$, giving $`P\le1+\lfloor n/L\rfloor`$. At step $`d\in\mathcal D`$ the numbers of negative and positive points in the relevant residue class sum to at most $`1+\lfloor n/d\rfloor`$. Take one point from each side as endpoints and exclude the adjacent pair across zero. Thus

```math
I\le\sum_{\substack{d\le D\\d\in\mathcal D}}
  \left(\left\lfloor(1+\lfloor n/d\rfloor)^2/4\right\rfloor-1\right).
```

To verify (3) gives at most $`Z`$, we need

```math
I+\delta\le n-\lfloor n/L\rfloor+V-\lfloor U/3\rfloor. \tag{4}
```

The procedure `straddle` checks all $`D`$ allowed by (2) and all choices of $`Q`$ with $`D\in\mathcal D`$. It uses $`E=Q`$ or a subset of size one or two, taking the best bound. Here are the full numerical rules.

* A modulus $`q`$ divides between $`\lfloor n/q\rfloor-1`$ and $`\lfloor n/q\rfloor`$ nonzero points. Thus for $`V`$ we can sum $`\binom{\lfloor n/q\rfloor-1}2`$ over $`E`$ and subtract $`\binom{\lfloor n/(qe)\rfloor}2`$ over unordered pairs in $`E`$. For $`U`$ in the full set we may sum, over $`q\in E`$, the binomial coefficient with bottom two and top $`\sum_{e\in E\setminus\{q\}}\lfloor n/(qe)\rfloor`$. Both coordinates must have a further label. For $`\delta`$ use $`m\le\lfloor n/2\rfloor`$.
* For the cases below $`n=600`$ where these inequalities do not suffice, use the actual position $`m`$ and count $`V,U,\delta`$ directly with $`E=Q`$. For each $`d\in\mathcal D`$ up to $`D`$ maximize over $`1\le c\lt d`$ with no $`q\in Q`$ dividing both $`c`$ and $`d`$. The two sides have sizes $`\lfloor(m+c)/d\rfloor`$ and $`\lfloor(M+d-c)/d\rfloor`$. Use their product minus one or zero, whichever is larger.
* For $`n\ge600`$ let $`J=\mathcal D\cap[1,D]`$. Define
```math
\begin{aligned}
a={}&\sum_{q\in E}q^{-2}
-\sum_{\substack{q,e\in E\\q\lt e}}(qe)^{-2}
-\frac{\mathbf1_{\lvert E\rvert>2}}3
\sum_{q\in E}q^{-2}\left(\sum_{e\in E\setminus\{q\}}e^{-1}\right)^2
-\frac12\sum_{d\in J}d^{-2},
\\b_0={}&5\sum_{q\in E}q^{-1}+\sum_{d\in J}d^{-1}-3/2+2/D.
\end{aligned}
```

The number of nonzero multiples is at least $`n/q-2`$, so each single-modulus contribution to $`V`$ is at least $`n^2/(2q^2)-5n/(2q)`$. Bound the overlap terms and $`U`$ as above using $`\binom z2\le z^2/2`$. Also $`I\le\sum_{d\in J}(n^2/(4d^2)+n/(2d))`$, $`\delta\le n/4`$ and $`L\ge D`$. Consequently (4) follows from $`a\ge0`$ and $`600a\ge b_0`$. The procedure `enough` verifies these sufficient inequalities for at least one choice of $`E`$ per profile by rounding each positive term of $`a`$ down, its deductions up and the positive terms of $`b_0`$ up in units of $`10^{-6}`$. Inner reciprocal sums in the deductions are also rounded up.

This finishes the case in which all avoiders straddle zero.

## 5. An avoider lies wholly on one side

By reflection we can assume some avoider lies to the right of zero. Write the ground as $`[-m,M]`$ with $`m+M=n`$ and now allow either side to be longer. Put

```math
t=\max_A\min A,\qquad u=\min_A\max A ,
```

where both extrema are over the avoiders. Then $`1\le t\le u`$ since all avoiders meet. Split the positive side into

```math
Q=[1,t-1],\qquad B_0=[t,u],\qquad X=[u+1,M],
```

of sizes $`w,r,h`$ respectively. Use $`x=m+w`$ and note that $`n=x+r+h`$. We have $`P\le r`$ since the nonzero endpoint of each actual pair is in every avoider. If $`D>1`$, then $`P\le 1+\lfloor(r-1)/D\rfloor`$ by an actual avoider of step $`D`$.

Every rooted member meets the avoider starting at $`t`$, and so has a point at least $`t`$. We count the rooted crooked members by their intrinsic pairs, giving priority to pairs meeting $`B_0`$. The following two bounds will pay for members with no intrinsic pair reaching $`t`$.

```math
\begin{aligned}
J(t)&=\#\{1\le d\lt e\lt t:d\nmid e,\ d\lceil t/d\rceil=e\lceil t/e\rceil\},
\\K_-(m,w)&=\sum_{d=1}^w
 \#\{1\le v\le\lfloor m/d\rfloor:\gcd(v,1+\lfloor w/d\rfloor)>1\}.
\end{aligned}
```

**Exceptional members.** At most $`J(t)+K_-(m,w)`$ crooked members lack an intrinsic pair with a point at least $`t`$.

Indeed for such a member $`S`$ put $`g=\max S\ge t`$. All hulls with $`g`$ are present. Its positive part is a union of full grids from zero to $`g`$ with steps dividing $`g`$, omitting zero. Use the divisibility-minimal steps. If two such steps are $`d\lt e`$, their gcd is absent, so their pair is intrinsic, and $`d,e\lt t`$. Also $`g-d\ne e`$ since $`d,e`$ are distinct proper divisors of $`g`$. The pair $`\{g-d,e\}`$ has the same missing gcd. Therefore $`g-d\lt t`$ and $`g-e\lt t`$, giving a pair counted by $`J(t)`$. Its privacy gives the bound.

If there is only one minimal step $`d`$, all coordinates are multiples of $`d`$, including negative ones by their hulls with $`g`$. There is a negative point $`-vd`$ whose hull with $`d`$ is missing, since otherwise $`S`$ would be an AP. Thus $`d\le w`$. Its hull with the first multiple $`(1+\lfloor w/d\rfloor)d`$ at least $`t`$ must be present. This forces $`\gcd(v,1+\lfloor w/d\rfloor)>1`$. The private pair $`\{d,-vd\}`$ gives the second count.

**The remaining crooked members.** If there is an intrinsic pair meeting $`B_0`$, select one. Otherwise choose an intrinsic pair joining $`[-m,-1]\cup Q`$ to $`X`$, minimizing the distance between its two points.

To see why this is possible, suppose we have only an intrinsic pair with both points in $`X`$ among those reaching $`t`$. There is a nonzero point outside $`X`$ because $`S`$ meets the avoider ending at $`u`$. Choose such a point of smallest absolute value. Its hulls with the two points in $`X`$ must be present. Each has step equal to the chosen absolute value, since a smaller step would give a nonzero point closer to zero on the chosen side. The two hulls then contain the hull of the intrinsic pair, a contradiction.

### Positive pairs across the middle and ordinary avoiders

Consider a selected pair $`\{a,b\}`$ with $`a\in Q`$ and $`b\in X`$. Either $`S\cap[a,b]=\{a,b\}`$ (a gap), or that trace is crooked. For if the trace were an AP of at least three points, take consecutive points straddling the cut between $`t-1`$ and $`t`$. They either meet $`B_0`$ or cross it at smaller separation. Their hull must be present. Its step is their difference since no intermediate point of $`S`$ exists. This grid from zero and the AP trace together fill the hull of $`\{a,b\}`$ with zero, a contradiction.

The number of these selected pairs **plus all ordinary interval avoiders** is at most

```math
(w+1)(h+1). \tag{5}
```

For the proof, list the starts $`i_1\lt\cdots\lt i_k`$ of the actual ordinary interval avoiders. Each is in $`[1,t]`$, since an ordinary avoider meeting the right-sided witness is wholly positive. For every listed start let $`L_j,H_j`$ be the least and greatest ends, both at least $`u`$. At start $`i_j`$ there are at most $`H_j-L_j+1`$ intervals. A selected pair starting there with crooked trace must end past $`H_j`$, since the trace on the actual interval ending there must be an AP. Thus there are at most $`M-H_j`$ such pairs. For $`j\lt k`$ gap pairs starting there have end at most $`L_{j+1}`$, or they miss the interval $`[i_{j+1},L_{j+1}]`$. There are at most $`L_{j+1}-u`$ of them. All pair counts use privacy.

At a listed start other than the last the three counts therefore sum to at most $`h+1+L_{j+1}-L_j`$. Every unlisted start in $`Q`$ has at most $`h`$ pairs. If $`t`$ is listed, it is the final start and has only the interval count at most $`M-L_k+1`$. If the final listed start is less than $`t`$, bound its gap count by $`h`$ and use the extra position $`t`$ to cover this term. In both cases telescoping gives (5). With no listed start the bound is immediate.

## 6. Counting the middle exactly

We still have the selected pairs meeting $`B_0`$, the selected pairs from the negative side to $`X`$, all rooted APs of size at least three, and the nonordinary avoiders. Our initial allocation is one place for each pair meeting $`B_0`$ on the nonzero ground, plus $`mh`$ for the negative-to-$`X`$ pairs.

### Rooted APs ending in the middle

At step $`d`$ use the normalized coordinates

```math
k=\lfloor m/d\rfloor,\quad l=\lfloor w/d\rfloor,\quad
j=\lfloor u/d\rfloor,\quad z=\lfloor M/d\rfloor .
```

Let $`C_0(a,b)`$ count coprime positive pairs in $`[1,a]\times[1,b]`$ and let $`\Phi(v)`$ count unordered coprime pairs of distinct positive integers at most $`v`$. Define

```math
F_k(v)=(k+1)v-C_0(k,v)-\Phi(v),\qquad
G(k,l,j)=\max\left(\{0\}\cup
 \{F_k(v)-F_k(l)-\mathbf1_{l=0}:l\lt v\le j\}\right).
```

Take a step with some rooted AP of size at least three ending in $`B_0`$. Write $`v`$ for the largest such normalized right endpoint. The AP attaining it contains all the nonnegative grid points through $`v`$. No selected intrinsic pair of gcd $`d`$ can have both points positive with larger normalized coordinate in $`(l,v]`$. These pairs release $`\Phi(v)-\Phi(l)`$ places.

For the mixed signs use the rectangle $`[-k,0]\times(l,v]`$ in normalized units. Each actual rooted AP in question uses its endpoints. Each selected intrinsic pair of gcd $`d`$ here uses its own cell. They do not collide, since the AP would contain the pair and zero. The cell $`(0,1)`$ when available is unused because it gives only two points. The original allocation in this rectangle was $`C_0(k,v)-C_0(k,l)`$ places. Subtracting this and the released places from the rectangle bound gives precisely the expression defining $`G`$. This is an upper bound for the extra places needed, also valid if no such AP is present.

### Rooted APs ending past the middle

A rooted AP starting at zero and ending past $`u`$ has normalized end $`b>j`$ with $`b\ge2`$. We must have $`j>0`$, since the AP meets the avoider with maximum $`u`$. If there is some $`i\in(l,j]`$ coprime to $`b`$, use the pair $`\{id,bd\}`$. Its physical gcd and its larger point determine the AP. It touches $`B_0`$ and cannot be an intrinsic pair. These slots were untouched in the preceding calculation.

Let $`\eta_d`$ count the remaining possible $`b\in[\max(2,j+1),z]`$ with no such $`i`$, setting $`\eta_d=0`$ when $`j=0`$. In particular $`\eta_d=0`$ for $`l=0`$ by $`i=1`$. We also have

```math
\eta_1\le\max(0,h-1),
```

because if $`h>0`$ then $`u+1`$ can be paired with $`u`$.

The ordinary rooted intervals starting at a negative point and ending past $`u`$ fit together with all negative-to-$`X`$ selected pairs in the $`mh`$ places, using their physical endpoints. For $`d>1`$ count these APs separately at cost at most $`k(z-j)`$. The extra rooted cost at step $`d`$ is therefore bounded by

```math
X_d=G(k,l,j)+\eta_d+\mathbf1_{d>1}k(z-j).
```

In particular $`X_d=0`$ for $`d>x=m+w`$. Indeed $`G(0,0,j)=0`$ since each positive integer at least two contributes at least one to $`\Phi`$.

### Nonordinary avoiders and the final inequality

At each step $`2\le d\le D`$ let $`T_{d,b}`$ count the APs of residue $`b`$ modulo $`d`$ on the actual ground which avoid zero, have length at least $`a_0`$, start at most $`t`$ and end at least $`u`$. The actual avoiders of that step all lie in one residue. If it is nonzero, no rooted AP of that step can occur, so all of $`X_d`$ is saved. Thus the additional cost at that step is at most

```math
E_d=\max\left(T_{d,0},\max_{1\le b\lt d}(T_{d,b}-X_d)\right).
```

To check the bookkeeping, the pair allocation in this section was $`\binom n2-\binom{x+h}2+mh`$. Add (5), the exceptional terms in §5, $`P`$ and the extra costs. After subtracting $`Z=1+n+\binom n2`$ we find

```math
\begin{aligned}
\lvert\mathcal F\rvert-Z
&\le J(t)+K_-(m,w)-m-\binom x2-\binom h2
\\&\quad+\sum_{d\ge1}X_d+\sum_{d=2}^D E_d -(r-P).
\end{aligned} \tag{6}
```

Here $`r-P\ge0`$ and if $`D\ge2`$ then $`r-P\ge r-1-\lfloor(r-1)/D\rfloor\ge\lfloor r/2\rfloor`$. In §7 we bound (6) away from a finite range. Section 8 checks the remaining parameters, using two further restrictions on actual avoiders.

## 7. Bounding the infinite range

Let $`G_\infty(k,l)=\sup_{j\ge l}G(k,l,j)`$ and set

```math
\begin{aligned}
T_D^*&=\sum_{2\le d\le D}
  (1+\lfloor(x+1)/d\rfloor)(1+\lfloor h/d\rfloor)
  +\sum_{D\lt d\le x}\lfloor x/d\rfloor\lceil h/d\rceil,
\\W_D&=J(t)+K_-(m,w)-m
  +\sum_{d=1}^m G_\infty(\lfloor m/d\rfloor,\lfloor w/d\rfloor)
\\&\quad-\binom x2-\binom h2+\max(0,h-1)+T_D^* .
```

We claim

```math
\lvert\mathcal F\rvert-Z\le W_D-(r-P). \tag{7}
```

First $`G_\infty(0,l)=0`$ for every $`l`$ by the increments of $`\Phi`$. At step $`d>1`$ the remaining rooted cost after $`G`$ is at most $`(k+\mathbf1_{d\le w})(z-j)`$. For $`d>D`$ this is at most $`\lfloor x/d\rfloor\lceil h/d\rceil`$. For $`2\le d\le D`$ consider the two possibilities in $`E_d`$. With nonzero residue, we need only count the possible avoiders. The starts are in $`[-m,t]`$ and the ends in $`[u,M]`$, in a single residue, giving the first product in $`T_D^*`$. In residue zero the possible avoiders start at positive multiples through $`t=w+1`$. Including the rooted cost, we use at most

```math
k+\mathbf1_{d\le w}+\lfloor(w+1)/d\rfloor\le 1+\lfloor(x+1)/d\rfloor
```

left positions per end. The ends must all be multiples in $`[u,M]`$. This proves (7).

The expression $`T_D^*`$ is nondecreasing in $`D`$. Expanding the products for $`D\le22`$ gives

```math
T_D^*\le .645(x+1)h+(x+1)\log(x+1)+h\log22+21 .
```

Here we used $`\zeta(2)\lt1.645`$ (sum through 100 and bound the tail by $`1/100`$) and $`\sum_{2\le d\le b}1/d\le\log b`$. For $`x>0`$ we also have $`J(t)+K_-(m,w)\le x(1+\log x)`$. Indeed, given $`d`$ in $`J(t)`$ put $`g=d(1+\lfloor w/d\rfloor)`$. The integer $`g/e`$ is at most $`\lfloor w/d\rfloor`$ and determines $`e`$. For $`K_-`$ simply sum $`\lfloor m/d\rfloor`$ for $`d\le m`$. Both counts vanish for $`x=0`$.

### Estimates for the increase of $`F_k`$

We use the bounds

```math
\begin{aligned}
G_\infty(k,l)&\le .13k^2+k
 &&(1\le k\le5000,\ 0\le l\le5000,\ \text{or }1\le k\lt100,\ l\ge0),
\\G_\infty(k,l)&\le .141k^2+k(5+4\log k)
 &&(k\ge1,\ l\ge0).
\end{aligned} \tag{8}
```

For the first bound `drawups` forms the values of $`F_k`$ through $`V=20000`$ by the increments

```math
k+1-\#\{1\le a\le k:\gcd(a,i)=1\}-\varphi(i)
```

at $`i`$, taking the last term to be zero at $`i=1`$. It tracks suffix maxima, checking the first bound even without the subtraction for $`l=0`$. For $`k\lt100`$ there is no later increase since $`\varphi(i)\ge\sqrt{i/2}>100`$ for $`i>V`$. This lower bound follows by multiplying $`\varphi(p^a)^2/p^a=p^{a-2}(p-1)^2`$ over the prime powers. Only the factor for $`2^1`$ can be below one.

For $`k,l\le5000`$ and $`v>V`$ we have

```math
\Phi(v)\ge\binom v2-\sum_{p\ \mathrm{prime},\,p\le v}
  \binom{\lfloor v/p\rfloor}2\ge .27v^2-v/2 ,
```

since the sum of inverse squares of primes through 128 plus $`1/128`$ is below .46. Thus

```math
F_k(v)-F_k(l)\le5001(v-l)-.27v^2+v/2+l^2/2\lt0 .
```

This proves the first bound and justifies retaining the exact small values of $`G_\infty`$ from the same computation.

For the second bound we can assume $`k\ge100`$. Put $`v=l+b`$ with $`b\ge1`$ and $`H_a=\sum_{i=1}^a 1/i`$. Coprime counting by Möbius inversion gives

```math
\begin{aligned}
C_0(k,v)-C_0(k,l)&\ge .6kb-(k+b)H_k-b,
\\\Phi(v)-\Phi(l)&\ge .30 b^2-1.5bH_b-b/2 .
\end{aligned}
```

For the rectangle the product of the two counts of multiples of $`d\le k`$ differs from $`kb/d^2`$ by at most $`(k+b)/d`$. In the second line count just the pairs inside $`(l,v]`$. If there are $`c`$ multiples of $`d\le b`$ there, then $`\lvert\binom c2-(b/d)^2/2\rvert\le1.5b/d`$ by taking the two possible roundings. In each main term use $`\sum_{d\ge1}\mu(d)/d^2=1/\zeta(2)>.6`$. Bounding the tails beyond $`k`$ and $`b`$ costs at most $`b`$ and $`b/2`$, respectively.

Consequently the increase is at most

```math
-.30b^2+(.4k+2.5+H_k+1.5H_b)b+kH_k.
```

Use $`H_k\le1+\log k`$ and $`H_b\le1+\log b\le\log k+b/k`$. The coefficient of $`b^2`$ is then at most $`-.285`$. Maximizing yields the bound

```math
k(1+\log k)+\frac{(.4k+3.5+2.5\log k)^2}{1.14}.
```

Expanding and using $`3.5+2.5\log k\le .151k`$ for $`k\ge100`$ gives (8).

### The cutoffs

For $`x\ge5000`$ write $`L=\log x`$. The sum of $`G_\infty`$ in $`W_D`$ is bounded by $`.232x^2+x(5+9L+2L^2)`$ by (8), since $`\sum_{d\le x}\log(x/d)/d\le L+L^2/2`$ by integration. Thus

```math
\begin{aligned}
W_D&\le -.268x^2-.5h^2+.645xh+x(8+11L+2L^2)+6h+21
\\&\le -.0599x^2+x(12+11L+2L^2)+39\lt0 .
\end{aligned}
```

Here we used $`(x+1)\log(x+1)\le x\log x+1.5x`$ and completed the square in $`h`$. For the last inequality divide by $`x^2`$ and check the decreasing expression at 5000.

For $`450\le x\lt5000`$ use the first bound of (8) to get a sum of at most $`.214x^2+x(1+L)`$. The same calculation gives

```math
W_D\le -.286x^2-.5h^2+.645xh+x(4+3L)+6h+21
\le -.0779x^2+(8+3L)x+39\lt0 ,
```

by checking at 450. For $`0\le x\lt450`$ and $`h\ge1000`$ we may discard the negative term in $`x^2`$ and bound $`W_D`$ by

```math
-.5h^2+(.645\cdot450+6)h+450(4+3\cdot7)+21\lt0 ,
```

also valid for $`x=0`$. This leaves $`0\le x\lt450`$ and $`0\le h\lt1000`$.

## 8. The remaining finite inequalities

Here are the details of the finite check for the one-sided case.

* For each $`x\lt450`$ maximize the first line of $`W_D`$ over $`0\le m\le x`$ with $`w=x-m`$. The function `side::verify` computes this with stored values of $`G_\infty`$, then loops over $`0\le h\lt1000`$. For $`D=1`$ the resulting maximum of $`W_1`$ is always nonpositive.
* For $`D\ge2`$ keep only $`r\ge1`$ with $`\lfloor r/2\rfloor`$ strictly below the resulting maximum of $`W_{22}`$, by (7). Now $`n=x+h+r`$ is determined, with largest value 168. Skip $`n\lt15`$. The avoider ending at $`u`$ has length at most $`x+r`$ since it misses zero. The one starting at $`t`$ has length at most $`h+r`$. Require both bounds to be at least $`a_0`$.
* For each remaining choice and every split $`x=m+w`$, `Profile::verify` computes (6) with $`r-P\ge0`$ when $`D=1`$, and with $`P\le1+\lfloor(r-1)/D\rfloor`$ for $`2\le D\le\lfloor n/(a_0-1)\rfloor`$. For example, `extra` counts the eligible APs at step $`d`$ from a given start $`i\le t`$ by counting final indices between $`\max(a_0-1,\lceil(u-i)/d\rceil)`$ and $`\lfloor(M-i)/d\rfloor`$, inclusive. It excludes starts at nonpositive multiples of $`d`$ and takes the maximum after the residue adjustment in §6.
* When the resulting bound is positive, `refine` tries each possible actual avoider $`W`$ of step $`D`$ with the same restrictions. We can now require all counted avoiders to meet $`W`$ and use $`P\le y=\lvert W\cap B_0\rvert`$. The cases still left are settled by the following separate count.

### An interval through a neighbor

Fix $`W`$ of length $`s`$. Let $`k`$ be the maximum size of an actual rooted ordinary interval of length at least three containing a point of $`W`$ adjacent to zero. Use $`k=0`$ if there is none. Then

```math
C\le sn-\binom{s+1}2-\max(0,k-2).
```

For $`k>0`$ let $`I`$ be a witnessing interval and $`q\in W\cap I`$ the neighbor of zero. Put $`q`$ first in the ordering used for (1). Each crooked member in this first group has a largest consecutive block about $`0,q`$ and a point of the member outside that block. This point is outside $`I`$ because the intersection with $`I`$ must be consecutive. It occurs in no other member of the group, since their intersection must likewise be consecutive. The first group thus costs at most $`n+1-k`$ in place of $`n-1`$, giving the improvement.

The procedure `contact` tries $`k=0,3,4,\ldots,n+1`$. For each choice count APs of size at least three as in §2, maximizing through a point separately at each step. Require that each AP meets $`W`$. A rooted AP ends at or beyond $`t`$ and cannot be an ordinary interval violating the upper bound $`k`$ just imposed. An avoider starts at or before $`t`$, ends at or beyond $`u`$ and has step at most $`D`$. In each case the sum of this AP count, $`y`$ and the displayed crooked bound is at most $`Z`$. This completes the proof.

## Reproduction and scope

Run from this directory with GCC and C++17.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic anchor.cpp -o /tmp/anchor272
/tmp/anchor272
```

Expected output follows.

```text
Sparse: 157 colorings, largest vertex count 376
Straddling: 172641 profiles, 180 with positions, 327 tail profiles
One side: 709459 profiles through n=168, 409 refinements, 1118 witnesses, 48 contact checks
```

All numerical tests in the program use integer arithmetic. The same output was obtained with `-O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all`. These are self-checks of the finite inequalities. There is no independent review or Lean verification.

The proof leaves open the general case of many crooked members spread over the ground with no point common to almost all of them.
