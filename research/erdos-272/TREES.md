# An exact weighted bound for nonprogressions through a point

Fix the ground $`[-l,r]\cap\mathbb Z`$, with $`l,r\ge0`$ integers, and put $`n=l+r`$, $`m=\min(l,r)`$, $`P(v)=\binom v2`$. Let $`\mathcal C`$ be a family of distinct nonprogressions containing zero, in which every two distinct members meet in an arithmetic progression (AP). As usual, one and two points count as APs. Call nonprogressions crooked.

**Theorem 1.** The maximum of $`\sum_{A\in\mathcal C}(|A|-2)`$ is

```math
\begin{aligned}
 &P(n)-\lfloor l/2\rfloor-\lfloor r/2\rfloor-m
 \\ &\quad+\lfloor l/4\rfloor+\lfloor r/4\rfloor+2\lfloor m/2\rfloor
 \\ &\quad+H(\min(\lfloor l/12\rfloor,\lfloor r/6\rfloor))
          +H(\min(\lfloor r/12\rfloor,\lfloor l/6\rfloor)),
\end{aligned}
\tag{1}
```

where $`H(t)`$ counts positive integers at most $`t`$ with even exponent of two.

In particular the sum is at most $`P(n)`$. More precisely it is at most $`P(n)-n/6+1/2`$. Indeed, $`\lfloor t/2\rfloor-\lfloor t/4\rfloor\ge(t-1)/4`$ and the two arguments of $`H`$ sum to at most $`n/12`$. Use symmetry if $`r\le l`$, or for $`l\le r`$ bound the first argument by $`l/12`$ and the second by $`r/12`$.

**Theorem 2.** One can put a tree on each $`A\setminus\{0\}`$ so that deleting at most

```math
E(n)=\lfloor n/8\rfloor+\lfloor n/12\rfloor
```

edges in total makes all the trees edge-disjoint. The graphs after deletion can be forests. This also works when some points of the ground are unavailable.

For instance, suppose $`M`$ nonzero points are available, and $`W`$ is any $`w`$ of them. We get the following local bound by counting tree edges meeting $`W`$.

```math
\sum_{A\in\mathcal C}\min(|A|-2, |A\cap W|)
\le P(M)-P(M-w)+E(n). \tag{2}
```

Indeed, a tree entirely in $`W`$ contributes all its edges. Otherwise orient it towards any vertex outside $`W`$ and take the outgoing edges at the vertices in $`W`$. Taking $`w=M`$ bounds the weighted sum by $`P(M)+E(n)`$ on a punctured ground.

These are structural results for the [Erdős 272](https://www.erdosproblems.com/272) problem. In an unrestricted family they apply at **each** point, after translation, to all the crooked members through it. In particular (1) divided by $`a-2`$ bounds their number when their sizes are at least $`a\ge3`$. Compare [Wu, equation (7)](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=7), which gives $`(P(n)+\sum_{d\le n}(\tau(d)-1)\lfloor n/d\rfloor)/(a-2)`$, with $`\tau`$ the divisor count. Our argument builds on Wu's pair and layer methods and [Yang's private pairs](https://arxiv.org/pdf/2607.23004#page=7). It does not settle the unrestricted cardinality problem.

## 1. The graph inside each member

A pair here consists of two distinct nonzero points. It is *bad* if adjoining zero gives a crooked triple. There are $`P(n)-\lfloor l/2\rfloor-\lfloor r/2\rfloor-m`$ bad pairs. The others have the form $`\{x,2x\}`$ or $`\{x,-x\}`$.

For $`x,y\in A\setminus\{0\}`$ let the hull of the pair be the AP on the extremes of $`0,x,y`$ with step $`\gcd(|x|,|y|)`$. It is contained in any AP containing the three points. Call the pair *intrinsic* in $`A`$ if this hull is not contained in $`A`$. Intrinsic pairs are bad, and no other member can even contain such a pair, by the AP condition on intersections.

Use the intrinsic pairs as edges on $`A\setminus\{0\}`$. They form a single component with edges, together with some isolated vertices. Indeed take a nonzero vertex of least absolute value $`d`$, reflecting so that the vertex is $`d`$. Take the largest consecutive block on the grid of step $`d`$ in $`A`$ about zero. All pairs within the block have their hulls present. Each vertex outside it forms an intrinsic pair with $`d`$. For a nonmultiple of $`d`$ this follows from minimality, and for a multiple there is a gap in the grid. At least one vertex lies outside by crookedness.

Write $`f_A`$ for the number of isolates and $`b_A`$ for the number of edges in excess of a spanning tree on the component with edges. The number of intrinsic pairs is

```math
|A|-2-f_A+b_A.
```

To prove (1) we must therefore count the isolates, with a saving of $`b_A`$ available. To get trees we will attach the isolates individually, without that saving.

## 2. What an isolated vertex forces

Fix $`x`$ and consider just the members in which it is isolated. Reflect if necessary so $`x=g>0`$. For each divisor $`d\mid g`$ the grid of index $`d`$ consists of the points of step $`g/d`$ from zero to $`g`$. Its layer consists of the points $`jg/d`$ with $`1\le j\lt d`$ and $`\gcd(j,d)=1`$. For $`d>1`$ there are $`\varphi(d)`$ such points.

For one of these members $`A`$ let $`e`$ be the lcm of the indices of the grids contained in $`A`$. Every prime power dividing $`e`$ is such an index. Every point $`z\in A`$ is a multiple of $`g/e`$, since its hull with $`g`$ supplies the grid of index $`g/\gcd(g,|z|)`$. The cases $`z=0,g`$ are immediate. In particular $`e>1`$, since otherwise these hulls would fill an AP of step $`g`$ on all of $`A`$.

For two such members with labels $`e,e'`$, the intersection has step $`g/\gcd(e,e')`$. Its points are multiples of that step, and it contains all grids indexed by prime powers common to the two labels. This forces the step since the intersection is an AP containing zero and $`g`$.

We charge an isolate at $`x`$ to a layer in its own member. Each unit assigned there can use a pair joining $`x`$ to a point of the layer. This pair cannot be intrinsic anywhere, by isolation and privacy. Moreover its endpoint of larger absolute value identifies $`x`$ and the other endpoint identifies the layer, so different accounts cannot use the same pair.

### Incomplete grid

If the grid of index $`e`$ is missing, take a divisibility-minimal divisor $`s\mid e`$ with missing grid. It has at least two distinct prime factors, and divides no other label at this $`x`$ by the intersection formula. Write $`s=p^j d`$ where $`p`$ is the least prime and $`p\nmid d`$. Charge the member to layer $`d`$, which it contains.

For fixed $`d`$ the removed primes are distinct since otherwise two exclusive divisors would be comparable. Moreover $`d`$ is odd and $`d>1`$. If its least prime is $`q`$, there are at most $`(q-1)/2\le\varphi(d)/2`$ primes below $`q`$. A charge to layer three requires $`s=2^j\cdot3`$.

### Complete grid

If the full grid of index $`e`$ is present, choose a point $`z`$ of $`A`$ beyond a gap of that grid on one side of $`[0,g]`$. Such a point exists since all its coordinates are multiples of $`g/e`$ and $`A`$ is crooked.

Choose the largest divisor $`u\mid e`$ for which the grid of index $`u`$ extends in $`A`$ all the way to $`z`$, including $`z`$ as a grid point. There is a choice by isolation of $`g`$, and $`u\lt e`$. Take any prime $`p\mid e/u`$ and charge to the occupied layer $`d=up`$.

For fixed $`u`$ and side the quotients $`e/u`$ are pairwise coprime. Otherwise the nearer of the two chosen exterior points is in both rows, also in case of a tie. Their AP intersection extends the grid of index $`\gcd(e,e')>u`$ to that point, contradicting maximality of $`u`$ for the nearer row. Consequently for each prime $`p\mid d`$ at most two charges arise this way at $`d`$, one on each side, since $`u=d/p`$ is fixed.

## 3. Assigning the charges

Let $`\omega(d)`$ count distinct prime divisors. For every $`d>1`$ except $`2,3,6`$ the charges fit into $`\varphi(d)`$ pairs. For odd $`d`$ we need $`2\omega(d)\le\varphi(d)/2`$. For a prime power other than three this holds directly, and for $`b\ge2`$ odd prime factors use $`2\cdot4^{b-1}\ge4b`$. For even $`d`$ we only need $`2\omega(d)\le\varphi(d)`$ since there are no incomplete charges. The same inequality handles at least two odd primes. For just one odd prime the totient is at least four except at six, and powers of two are immediate.

Here are the special rules, still using the reflected coordinates.

* At **six**, the charges have $`u=2`$ or $`3`$. Assign those with a positive exterior point to the two points of the layer, in any order. For a negative exterior point use $`\{g,-g/u\}`$ instead. This point is present by extension of the grid of index $`u`$. These new pairs are distinct since their larger endpoint in absolute value identifies the original $`x`$ and their ratio identifies $`u`$. They are bad and have opposite signs, unlike the layer pairs.
* At **three**, put up to two charges on the layer. An excess of one requires the incomplete charge and both complete charges, with $`u=1`$ and opposite sides. The incomplete charge requires $`6\mid g`$. The two complete charges require both $`-g`$ and $`2g`$ on the ground, by grid extension. Restoring signs, the number of possible excesses over both sides of zero is at most the sum of the two arguments of $`H`$ in (1), hence at most $`\lfloor n/12\rfloor`$.
* At **two**, all charges have $`u=1`$. There are at most two, one on each side of $`[0,g]`$, and $`g`$ is even. The **total** number at layer two, summed over all $`x`$, is at most

```math
\lfloor l/4\rfloor+\lfloor r/4\rfloor+2\lfloor m/2\rfloor.
```

Indeed a positive exterior point needs room for $`2g`$ and a negative one for $`-g`$.

This proves Theorem 2 as follows. At layer two use the one available internal pair. For a second charge use $`\{x,-x\}`$ from the member with negative exterior point in the reflected coordinates. If both $`x`$ and $`-x`$ need this pair, give it to just one. A conflict requires room for both $`2x`$ and $`-2x`$ with $`x`$ even. This leaves at most $`\lfloor n/8\rfloor`$ charges unpaid at layer two.

For each member take a spanning tree on its component with edges. Join each paid isolate to the other endpoint of its assigned pair. These pairs all belong to the member being charged, and are distinct across the entire family. Their directions from the isolates decrease absolute value except on a pair of opposite points of equal magnitude, where at most one direction occurs. Thus the directed paths end in the tree or at unpaid isolates. Attach each unpaid isolate to a vertex in the original tree. This gives a tree on all the required vertices. Only these last attachments need be deleted for edge-disjointness. The counts at layers two and three prove the assertion.

## 4. Exact cost of layer three

For Theorem 1 count all layer-two charges separately. With these omitted, the assigned pairs of §3 and all the intrinsic pairs are distinct bad pairs belonging to the members. Let $`K`$ count the bad pairs in the union of the pair sets of the members, counting a pair just once. By §1 this gives

```math
\sum_{A\in\mathcal C} (|A|-2)
\le K + \#\{\text{layer-two charges}\}
       + \#\{\text{layer-three excesses}\}-\sum_A b_A.
\tag{3}
```

One useful consequence already follows. Keeping all the cycles on the left gives

```math
\sum_{A\in\mathcal C} (|A|-2+b_A)\le P(n)-n/6+1/2.
```

Indeed use the bad pair count, the layer-two count and $`\lfloor n/12\rfloor`$ for layer three, as in the estimate after (1). In particular a dense intrinsic graph in even a few members reduces the budget for all the others.

We sharpen the count of excesses according to the missing index $`s=2^j\cdot3`$ on the incomplete charge.

### Indices with $`j\ge2`$ supply cycles

For such an excess at $`x`$ the corresponding incomplete member contains both the full grids of indices $`2^j`$ and three. The four pairs between

```math
\{x/2^j,3x/2^j\}\quad\text{and}\quad \{x/3,2x/3\}
```

are intrinsic. Indeed for each pair the lcm of the reduced denominators, in units of $`x`$, is $`s`$. If its hull with zero is present, the positive gcd of the two coordinates after reflection is a point in the member. The gcd of this point with $`g`$ is $`g/s`$. Isolation at $`g`$ then supplies the missing grid of index $`s`$.

These four-cycles in any fixed member are independent in its cycle space. Otherwise take a nonempty binary sum vanishing on every edge, and a cycle of least $`j`$ in it. Its edge from $`x/2^j`$ to $`x/3`$ cannot cancel. In reduced form the possible ratios of second-list points to first-list points in a cycle of index $`k`$ are

```math
2^k/3,\quad 2^{k+1}/3,\quad 2^k/9,\quad 2^{k+1}/9.
```

The direction can be recognized by the even numerator. The ratio $`2^j/3`$ therefore identifies $`k=j`$ in this sum, and the actual edge identifies $`x`$. There is at most one excess at that signed coordinate. This proves independence.

The dimension of the cycle space is $`b_A`$ since restriction to the edges outside a spanning tree on the nontrivial component is bijective. Each such edge gives its own fundamental cycle, and a tree alone supports no nonzero cycle. Hence $`\sum b_A`$ pays for all excesses with $`j\ge2`$.

### Index six forbids doubling

Suppose an excess at $`x`$ is left, so $`s=6`$. There is a complete member charged to layer three with $`u=1`$ extending to the positive exterior side after reflection. In the original coordinates it contains

```math
0,\quad x/3,\quad 2x/3,\quad x,\quad 2x.
```

An excess of index six at $`2x`$ would require an incomplete member at $`2x`$ containing

```math
0,\quad 2x/3,\quad x,\quad 4x/3,\quad 2x
```

but missing the full grid of step $`|x|/3`$ from zero to $`2x`$. If these are distinct members, their intersection is an AP containing $`0,2x/3,x,2x`$ and therefore supplies that grid. If they coincide, isolation at $`2x`$ with $`x/3`$ gives the same contradiction.

Write $`|x|=6d`$. For each sign the allowed $`d`$ lie within the corresponding argument of $`H`$ in (1), and no two can differ by a factor of two. Among $`1,\ldots,t`$ the largest such set has size $`H(t)`$. Partition by odd part into chains with successive ratio two. At most the ceiling of half the length can be selected in each, attained by taking the even exponents. This proves the upper bound in (1) by (3).

## 5. Attainment

Begin with all crooked triples through zero. Add the following larger sets, deleting any triple contained in one of them. A displayed list gives the nonzero points, in units of the signed scale $`d\ne0`$.

* For every scale include each of $`\{1,2,4\}`$ and $`\{1,2,-2\}`$ that fits the ground.
* When the exponent of two in $`|d|`$ is even and both $`12d`$ and $`-6d`$ fit the ground, include all three lists

```math
\{2,4,6,12\},\quad\{2,4,6,-6\},\quad\{2,3,4,6\}.
```

A first-kind list has just one bad pair, $`\{1,4\}`$ or $`\{1,-2\}`$. It is intrinsic, so the set is crooked. Each increases the sum by one after the deletion. Their number is the second line of (1).

Within a group of three, the pairwise intersections after restoring zero are $`\{0,2,4,6\}`$. The three lists share the bad pairs $`\{2,6\},\{4,6\}`$. Their further bad pairs are respectively

```math
\{2,12\},\{4,12\}\qquad
\{2,-6\},\{4,-6\}\qquad
\{2,3\},\{3,4\}.
```

These further pairs are intrinsic. Each group earns $`3\cdot3-8=1`$ unit. The number of groups is the last line of (1).

There is no sharing of bad pairs between different groups or with the first kind. To check this, the absolute ratios of larger to smaller magnitude on same-sign pairs in the three lists are $`3,3/2,6,4/3`$. Repetitions of a ratio on different pairs require scales differing by a factor of two to produce the same pair, and signs must agree. For opposite signs the absolute ratios are three and $`3/2`$, each determining its pair and scale from the two points. Neither list of ratios includes the first-kind value for that sign pattern. First-kind pairs themselves determine the scale and shape.

Finally, any three distinct nonzero points have a bad pair. Two points on the same side forming an AP with zero have absolute ratio two, so three such points cannot be on the same side, and one point of the opposite sign cannot be the negative of both. Thus common nonzero points with no bad pair always give an AP after adjoining zero. This proves all remaining intersection conditions. The construction attains (1).

## Optional checks

Run `python3 trees.py` here with Python 3.10 or later. [The script](trees.py) checks the construction directly for all spans through 71 up to reflection. For spans through ten it also forms a graph on **all** crooked subsets containing zero, joining compatible pairs, and checks the upper bound on clique weight. A greedy multicoloring covers vertices by independent sets with enough total color weight at each vertex. A clique uses at most one vertex from each independent set. If this does not give the bound, the search branches on a vertex whose weight was not fully covered within the budget, restricting to its neighbors. Every violating clique would contain such a vertex.

Both proofs are independent of these finite checks. The note is self-checked, without independent review or Lean verification.
