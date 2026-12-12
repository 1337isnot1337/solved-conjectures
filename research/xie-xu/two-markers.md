# Only one forbidden pair can survive at minimum order

**Structural reduction for [Xie and Xu, Conjecture 4.4](https://arxiv.org/pdf/2408.09152v2#page=15), 12 December 2026.** Consider the stronger product-weight problem in the [marginal note](marginals.md). A forbidden pair means a two-element set outside the downset. If any weighted violation exists, fix a violating system of least ground-set size $`n`$, and any index $`k`$ where it admits a violation. Write $`\ell=n-k`$ and

```math
 R=\frac{I_{k-1}I_{k+1}}{I_k^2},\qquad
 \Lambda(k,\ell)=\frac{k\ell}{(k+1)(\ell+1)},\qquad
 R_*=\sup_{w\gt0}R(w)\gt\Lambda(k,\ell).
```

**Theorem.** Exactly one of the following occurs.

1. Every pair is feasible. The supremum is attained at finite positive weights.
2. There is just one forbidden pair $`\{x,y\}`$. At suitable fixed positive weights one obtains the supremum by multiplying the weights of $`x,y`$ by the same factor tending to infinity. The extremal ratio is the one for a positive mixture of their two links, at index $`k-1`$ with the original threshold $`\Lambda(k,\ell)`$.

In both cases the optimizing distributions below realize all four membership patterns on each other pair across the three levels. The theorem reduces a search for a smallest **weighted** failure to two cases. Neither has been excluded. In particular it gives no assertion that a smallest unweighted failure must already have this form.

## The three limiting levels

Use the maximizing sequence from the [marginal proof](marginals.md), passing to limits of the probability of each individual set on the levels $`k-1,k,k+1`$. Write $`P_-,P_0,P_+`$ for these three probability measures, and call a set selected if its limit probability is positive. We will use the following conclusions of that proof for the inclusion probabilities of every element $`i`$.

```math
 0\lt b_i=P_0(i)\lt1,\qquad P_-(i)=b_i-\delta_i,\qquad
 P_+(i)=b_i+\delta_i,\qquad \delta_i\ne0 .
 \tag{1}
```

A finite-dimensional observation keeps track of every scale of weights at once. There are vectors $`u,v`$ such that on each of the three levels the selected sets are exactly the maximizers of $`v(S)=\sum_{i\in S}v_i`$, and the limiting measure there is proportional to $`\exp(u(S))`$ on those sets.

To see this, project the logarithmic weight vectors onto the span of the differences of indicator vectors of selected sets of the same size, using all three levels. The projections converge to some $`u`$, since inner products with the spanning differences are log probability ratios with finite limits. The orthogonal remainders are constant on selected sets of each size. Within that size the score of every unselected feasible set falls infinitely far below them, since the projections stay bounded. One sufficiently late remainder therefore serves as $`v`$ for all levels simultaneously.

By (1) the three maximizing scores form an arithmetic progression. Subtract its common difference from every coordinate of $`v`$. The scores now all equal the same $`M`$. If a selected middle set contains $`i`$, deleting $`i`$ gives a feasible lower set, so $`M-v_i\le M`$. Thus all coordinates of $`v`$ are nonnegative by (1).

Let $`H=\{i:v_i\gt0\}`$, $`h=|H|`$, and let $`L`$ be the other $`q=n-h`$ elements. If $`H`$ is empty, the actual weights $`\exp(u_i)`$ attain $`R_*`$. In fact the limiting ratio is the ratio of the three weight totals on selected sets at these weights. For the proof, within each level the unselected part has negligible relative mass. On the selected part the orthogonal remainders above give three common scores in arithmetic progression by (1), so their exponential factors cancel from the ratio. This also proves the ratio formula for nonempty $`H`$.

## Reducing the number of choices on the positive coordinates

Suppose $`H`$ is nonempty. Intersect a selected lower set with $`H`$ to get $`U_0`$ of score $`M`$. Every feasible set of at most $`k`$ elements can be extended to size $`k`$ by repeatedly augmenting toward a fixed feasible $`(k+1)`$-set. Thus no point of $`H`$ can be added to $`U_0`$ while preserving feasibility, since the score would then exceed $`M`$. By additive 2-augmentation every feasible subset of $`H`$ has size at most $`|U_0|+1\le k`$.

It follows that the maximum score on all feasible subsets of $`H`$ is $`M`$. Let $`\mathcal U`$ consist of all those attaining it. Each is maximal in that restriction, so their sizes differ by at most one. All are nonempty since every point occurs in a selected middle set. For each $`U\in\mathcal U`$ define the link on $`L`$ by

```math
 \mathcal A_U=\{S\subseteq L: U\cup S\in\mathcal I\}.
```

These links have the following relation. For $`S\in\mathcal A_U`$, $`T\in\mathcal A_V`$,

```math
 |T|+|V|\ge |S|+|U|+2
 \quad\Longrightarrow\quad
 S+z\in\mathcal A_U\quad\text{for some }z\in T\setminus S .
 \tag{2}
```

Indeed no additional point of $`H`$ can augment $`U`$. The original axiom applied to the two unions therefore gives (2).

For a family $`\mathcal A`$ on $`L`$, let $`f_j(\mathcal A)`$ be its level total at weights $`\exp(u_i)`$, taking nonexistent levels as zero. The three selected totals giving $`R_*`$ are the positive linear combination, with coefficients $`\exp(u(U))`$, of the triples

```math
 \big(f_{k-1-r}(\mathcal A_U),\, f_{k-r}(\mathcal A_U),\,
 f_{k+1-r}(\mathcal A_U)\big),\qquad r=|U|.
```

We may retain at most two triples with new positive coefficients while keeping the outside totals fixed and never increasing the middle one. Indeed for more than two take a linear dependence of their two outside entries, choose its sign so the middle total does not increase, and move until some coefficient reaches zero. Terms with both outside entries zero can just be dropped. The middle total stays positive, since a positive last entry entails a positive middle entry by heredity and $`r\le k`$.

## Realizing the reduced ratio on fewer points

For a single retained choice of size $`r`$ use its link on $`q`$ points at index $`k-r`$. This contradicts minimality. Here and below the new two arguments of $`\Lambda`$ are positive because both outer totals are positive, and neither argument increases. Hence exceeding the old threshold suffices.

For two choices of different sizes $`r,r+1`$ write $`\mathcal A,\mathcal B`$ for the respective links. We have $`\mathcal B\subseteq\mathcal A`$. Indeed, for any $`T\in\mathcal B`$ grow the empty set in $`\mathcal A`$ toward $`T`$ by (2), which permits every step up to equality. On $`L`$ with one new point allow $`\mathcal A`$ when the point is absent, $`\mathcal B`$ on the remaining points when it is present. This is a downset, and (2) gives every required augmentation, including between the two types. Giving the new point the ratio of the second coefficient to the first realizes the reduced ratio at index $`k-r`$. The threshold arguments are $`k-r,\ell-h+r+1`$, and the order $`q+1`$ is smaller since $`h\ge r+1\ge2`$. Again this is impossible.

It remains to treat two choices of equal size $`r`$ with links $`\mathcal A,\mathcal B`$. In this case (2) applies in either direction whenever the difference of the low set sizes is at least two. Use two new points, called markers, and the following rules.

* With exactly one marker use its corresponding link.
* Do not permit both markers.
* With neither marker allow any set in $`\mathcal D`$, where $`\mathcal D`$ consists of the sets that become members of $`\mathcal A\cup\mathcal B`$ after removing at most one point.

This is a downset. To verify augmentation from $`S`$ toward $`T`$ at a size gap of at least two, remove the marker from each marked set to obtain its core. From an unmarked set remove at most one point to obtain a core in the union of the links, removing none if possible. If $`S`$ is unmarked and already in the union, any ordinary point of $`T\setminus S`$ works, and there is one since at most one point of $`T`$ is a marker. Otherwise the core of $`S`$ has size $`|S|-1`$, and that of $`T`$ has size at least $`|T|-1`$. Apply (2) to the cores. The new ordinary point cannot be one just removed from an unmarked $`S`$, since that would put $`S`$ in the union. This gives the required extension of $`S`$.

Give the markers weights equal to a common large factor times the two retained coefficients. At index $`k-r+1`$ the ratio tends to the reduced ratio because the unmarked totals do not grow. It exceeds the old threshold already at a finite factor. The new threshold arguments are $`k-r+1,\ell-h+r+1`$, with $`1\le r\le h-1`$ since the choices are distinct. If $`h\ge3`$ this contradicts minimality at order $`q+2`$.

Consequently the only possible nonempty $`H`$ consists of two points $`x,y`$, with optimal choices their two singletons. They cannot be feasible together by positivity of their scores. Multiplying their weights by a common factor tending to infinity selects exactly the three limiting levels constructed above.

## Excluding every other forbidden pair

More generally suppose some membership pattern on two distinct points $`i,j`$ never occurs on the selected levels. For each point call the corresponding bit of this missing pattern its designated bit. Multiply set weights by $`s`$ when the first bit is designated and by $`t`$ when the second is designated. This is an ordinary weight change up to a common factor, since reweighting absence by $`s`$ amounts to reweighting presence by $`1/s`$ and multiplying every weight by $`s`$.

Let $`A,B,C`$ be the three expectations of this multiplier under $`P_-,P_0,P_+`$. They are affine in $`s,t`$ as there is no joint occurrence. By (1), $`A+C=2B`$ identically, while $`A=C`$ defines a line through $`(1,1)`$ with both coefficients nonzero. Follow it to a finite point of the boundary of the nonnegative quadrant. If $`B\gt0`$ there, reweighting would retain the ratio $`R_*`$ with at least one bit forced. This contradicts minimality. Indeed on the original finite maximizing sequence, fixing that bit gives a deletion or contraction on one fewer point whose threshold does not increase. Any other zero multiplier is obtained by continuity within that minor. Passing to the limit gives $`R_*AC\le\Lambda(k,\ell)B^2`$.

Thus $`B=0`$. Both multipliers must be zero by (1), since each single designated bit has probability strictly below one on the middle level. Since $`A=C=B=0`$, exactly one designated bit occurs in every selected set. Neither point can be in $`L`$. Otherwise take a selected middle set containing such a point, which exists by (1), and delete that point. The resulting lower set is still selected because its score has not changed, contradicting the exact relation between the two bits.

Only $`x,y`$ in the two-marker case can therefore miss a pattern. A forbidden pair always misses joint presence. This completes the theorem.

## An extra test on pairs

Orient the bit of each point to mean presence if $`\delta_i\gt0`$ and absence otherwise. For any pair other than the exceptional one, let $`E`$ be the event that both oriented bits are one. Then

```math
 P_-(E)+P_+(E)\gt 2P_0(E),\qquad P_+(E)\gt P_0(E).
 \tag{3}
```

For the event that both oriented bits are zero, the strict sum inequality still holds, but the lower probability exceeds the middle one. In particular, every two points with increasing marginals must occur together on the selected upper level.

Use $`A,B,C`$ as above with these oriented bits. The expression $`A+C-2B`$ equals $`\eta(s-1)(t-1)`$ by (1). Maximality gives $`AC\le B^2`$ for every positive reweighting, by passing to the limit from the maximizing sequence. Near $`(1,1)`$ the equation $`C=A`$ has solutions with $`s-1,t-1`$ of opposite signs since both partial derivatives of $`C-A`$ are strictly positive there. Hence $`\eta\ge0`$.

If $`\eta=0`$, on each of the four patterns the middle mass is the average of the other two and is positive because that pattern occurs. The differences of upper and lower masses sum to zero. Either one difference is zero or two adjacent patterns have opposite signs, by connectivity of the square. Restricting to a pattern in the first case, or fixing the shared bit and reweighting the other in the second, gives equal positive totals on all three levels. This contradicts the same minor inequality used above, so $`\eta\gt0`$.

Now $`C\gt A`$ along $`s=t\gt1`$. This holds near one by the derivatives and equality anywhere on that ray is impossible since $`A+C\gt2B`$. Taking leading coefficients gives $`P_+(E)\ge P_-(E)`$. As their sum exceeds twice the middle mass by $`\eta`$, this proves (3). The ray $`0\lt s=t\lt1`$ gives the other event in the same way.

**Scope and checks.** This is a written reduction for [issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206). The marker construction uses only (2) and the two downsets. The [supplementary enumeration](marker_check.py) checks both constructions on all ordered pairs of eligible links through four low points. On four points there were 163 nonempty systems, 16,633 ordered pairs passing (2) with equal sizes of the indexing choices and 6,031 with sizes differing by one in the specified order. All outputs passed direct downset and augmentation tests. Run `python3 research/xie-xu/marker_check.py`. No independent review or Lean verification is claimed.
