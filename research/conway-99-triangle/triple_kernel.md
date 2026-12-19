# The 24 shared sites of three triangle exteriors

[Conway problem, #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Paired exteriors](OVERLAP.md) · [Source audit](overlap_sources.md)

**Partial result, 12 December 2026.** Choose any three triangles through a single vertex in a putative strongly regular graph with parameters $`(99,14,1,2)`$. Let $W$ be their common exterior, the 24 sites anticomplete to all three triangles, and put $Z=A[W]$. Its spectral radius is at most three. Every component with spectral radius three and at most twelve vertices has one of the following two forms.

* A cubic eight-set.
* A four-cycle with two new neighbors per cycle vertex, all eight new vertices distinct, plus a perfect matching on the eight. Here the cycle has weight one and the eight have weight one half in the normalization below. The four cycle labels partition the eight ordinary anchors. The labels of the other eight sites form a simple two-factor on those anchors.

Consequently a nonzero **real** eigenvector of $A$ supported in $W$ requires a cubic eight-set in $W$ or two components of the second type partitioning $W$. This is a necessary condition. No occurrence of either configuration is asserted. In particular this does not establish nonsingularity of $3I-Z$.

Yongxian Zhang's [tail budget](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/complementary-rank56/tail-budget.md) gives the cubic tails associated to complementary fields of charge two and squared norm twenty, their contact heights and multiplicity bound. His [windmill calculation](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/plus20-unit-windmills.md) recovers the center. We use the same heights. Our question here concerns arbitrary real Perron vectors, allowing nonintegral weights.

## Perron reduction

Write $o$ for the center. Its neighborhood is a matching of seven edges, called axes. Write $L$ for the six selected ends, $O$ for the other eight anchors, and $R$ for $o$ together with $L$. Each outer site has exactly two neighbors in this matching, the two common neighbors with $o$. They belong to different axes. Each such pair labels one site since the two anchors already share $o$. The labels of types $OO,OL,LL$ form $W,X,C$ of sizes $24,48,12$.

Set $`u=2e_o+\mathbf1_L`$. Its neighbor sum on $R$ equals $3u$, and

```math
h=(A-3I)u=2\mathbf1_O+2\mathbf1_C+\mathbf1_X.
```

Take any connected component $P$ of $W$ with Perron root $r$ and positive Perron vector $p$, extended by zero and normalized to sum eight. Then $p-u$ is centered. By anticompleteness its Rayleigh quotient is a weighted average of $r$ and three with positive coefficients. The largest centered adjacency eigenvalue is three. Hence $`r\le3`$, with equality precisely when

```math
(A-3I)p=h.
```

It follows that the only possible adjacency eigenvalue for a nonzero field supported on $W$ is three. Indeed the induced spectrum lies in $[-3,3]$, and the full spectrum is $14,3,-4$. The space of such fields is exactly the space of combinations of the normalized Perron vectors of the radius-three components with coefficients summing to zero. Thus there must be at least two such components for a nonzero field, and all but possibly one have size at most twelve.

## Local counts

Fix a component $P$ of radius three and order $`n\le12`$. All degrees $d_v$ and neighbor sums indexed by $`y\sim_P v`$ refer to this component. Every $`v\in P`$ meets two anchors of $O$. Counting its two common neighbors with each of the six selected ends gives twelve incidences at $X$ and $C$, with multiplicities one and two. It has twelve outer neighbors, so exactly $d_v$ neighbors are in $C$ and $12-2d_v$ in $X$.

The number of common neighbors outside $P$ of $v$ and the other vertices of $P$, counted with multiplicity, is

```math
2(n-1)-d_v-\sum_{y\sim_P v}(d_y-1)
=2(n-1)-\sum_{y\sim_P v} d_y.
```

Call weights greater than one high, weights one unit, and weights strictly between zero and one low. A high vertex cannot meet $X$ so has degree six. Its two anchors each share with it one neighbor. That neighbor lies in $P$ since it cannot be in $X$, and no $C$ site meets $O$. If the high weight is $a$, the shared neighbor has weight at least $a/3$ by the Perron equation, and at most $2-a$ by its anchor. Thus $`a\le3/2`$.

There are at most two high sites, since they have disjoint six-sets of contacts in $C$. At a low site $v$ each outside contact of height one needs at least one more site of $P$. Each of height two needs at least two more, except that one more might suffice if it is high. Let $t_v$ count the common outside neighbors with high sites, with multiplicity. The previous count gives

```math
\sum_{y\sim_P v}d_y
\le 2(n-1)-(12-2d_v)-2(2+d_v)+t_v
\le 6+t_v .
```

Two high sites must have a common neighbor in $P$ since they cannot share an outside contact. This neighbor cannot be low since its neighbor degrees sum to at least twelve and $`t_v\le4`$. It cannot have unit weight either, since it must meet $C$ and every site there already sees a high weight.


## Excluding a single high site

Let its weight be $a$ and its six neighbors in $P$ be $B$. They induce $m$ disjoint edges and $6-2m$ isolates. Each endpoint of an edge has unit weight, since the sum of its neighbor degrees is at least eight while the bound for a low neighbor of the high site is at most seven. Each isolate has low weight since it shares a height-two outside contact with the high site. The same bound allows each isolate one further neighbor at most, which must be a leaf in $P$.

Let $j$ count the isolates with such a leaf. The isolates have weight $a/3$ without a leaf and $3a/8$ with one. The Perron equation at the high site reads

```math
3a=2m+(6-2m)a/3+ja/24.
```

Thus $`m=1`$, since zero would need 24 leaves and $`m\ge2`$ gives $`a=48m/(24+16m-j)\gt3/2`$. Now $`a=48/(40-j)\le4/3`$. In the at most five remaining sites $D$ of $P$ outside the high site and $B$, each of the two unit endpoints needs neighbors of total weight $2-a$. Their neighbor sets in $D$ are disjoint since they already share the high site, and they cannot use any of the $j$ leaves. Hence $`j\le3`$.

Take an isolate without a leaf. Its ten contacts in $X$ each need a further weight $1-a/3$. This cannot be supplied entirely from $B$. One low weight is at most $1/2$, two sum to at least $2a/3$, and the required weight lies strictly between those bounds. Each contact must therefore meet $D$. Each member of $D$ can share at most two contacts with our isolate. Consequently $D$ has size five and every weight there is at most $1-a/3$. Since $`2-a\gt1-a/3`$, the two unit endpoints need at least four sites of $D$ between them. This gives $`j\le1`$ and $`a\le16/13`$. But the total weight in $D$ is $8-4a$, so

```math
8-4a\le5(1-a/3),\qquad a\ge9/7.
```

This contradiction rules out the last high case.

## Low weights

Suppose there are low sites and write $B$ for their set, $b$ for its size and $d_B$ for degree into $B$. Each outside contact of a low vertex $v$ sees another low weight since its weight sum is integral. Each unit neighbor of $v$ similarly sees at least two low sites. Count the common neighbors outside $P$ with the other low vertices to get

```math
14-d_v \le 2(b-1)-d_B(v)-\sum_{y\sim_P v}(d_B(y)-1).
```

Moving $d_v$ to the right replaces $d_B(y)-1$ by $d_B(y)-2$ on unit neighbors and leaves the low terms unchanged, after absorbing $-d_B(v)$. All the subtracted terms are nonnegative. Thus $`b\ge8`$.

Take a site $v$ of maximum low weight $a$. It has a unit neighbor. Otherwise its degree is at least three by the Perron equation. Any neighbor of $v$ with a unit neighbor would violate the low-site bound of six on the sum of neighbor degrees, since a unit site with a low neighbor has degree at least four. Hence all two-step walks from $v$ would end at low sites. There are at most six of them, and their total endpoint weight is $9a$, impossible.

The unit neighbor uses at least four of the six available degrees. With no other neighbor we have $a=1/3$, and with two further neighbors both are leaves, giving $a=3/7$. With just one further neighbor its degree is at most two, so $`3a\le1+(a+1)/3`$. In every case $`a\le1/2`$. We get

```math
8=\sum_{v\in P}p_v\le n-b/2\le 8 .
```

Equality forces twelve sites, with eight low sites of weight one half. Every low site now maximizes the low weight, so the argument above gives a unit neighbor. The weights then force exactly one unit and one low neighbor. Each unit site seeing a low vertex has exactly two low neighbors by equality in the common-neighbor bound for $b=8$. Thus all four unit sites see two low neighbors each, and their induced graph is two-regular, a four-cycle.

Each height-two outside contact meeting a low site must have one unit and two low contacts in $P$. Indeed the count giving the bound six is tight at every low site. A fourth low contact there would exceed the available count. All other height-two contacts have two unit neighbors in $P$. The eight anchors see at least one unit each and there are exactly eight unit incidences at them, proving both label assertions. The four adjacent unit pairs of the cycle each have one common neighbor, necessarily in $C$. This leaves eight sites in $C$ with one unit and two low contacts. The eight low sites are a matching octad in the sense of [Zhang's binary calculation](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/binary-octad-zero-layer.md), also immediate from reducing $2p$ modulo two.

Finally, without low or high weights the normalization and equation give a cubic eight-set. In this case $`2e_o+\mathbf1_O+p`$ is precisely a charge-two complementary field of squared norm twenty as in the tail budget. This completes the alternatives.
