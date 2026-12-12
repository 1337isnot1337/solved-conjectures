# Two points suffice at every ground size

**Theorem.** Let $`N\ge2`$. Let $`\mathcal F`$ consist of distinct subsets of $`[N]`$ with the entire intersection of every two distinct members a nonempty arithmetic progression (AP). Singletons and pairs count as APs. If some two points together meet every member, then

```math
\lvert\mathcal F\rvert\le B(N)=1+\binom N2+\left\lfloor\frac{N-1}4\right\rfloor.
```

The pair need not be a member. [Szabó's construction](https://arxiv.org/pdf/2607.23004#page=3) gives equality for $`N\ge3`$ with a common point. For $`N=2`$ take the full set and one singleton.

Thus **any counterexample to [Yang's Conjecture 1.3](https://arxiv.org/pdf/2607.23004#page=2) must have transversal number at least three**. This is a partial result on [Erdős problem 272](https://www.erdosproblems.com/272). The case with no two-point transversal remains open here.

The new range of the proof is $`16\le N\le51`$. For the smaller sizes use [Yang](https://arxiv.org/abs/2607.23004) and [Albayrak](https://doi.org/10.5281/zenodo.24894954), and for $`N\ge52`$ use [the large-ground proof](TWO-POINTS.md). As there, we use the AP core and intrinsic-pair methods of [Wu](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf), with the arguments given in this directory. We do not need a reported unrestricted threshold.

[Albayrak, version 4.1, Theorem 4.3](https://doi.org/10.5281/zenodo.25113895) treats a transversal consisting of the two endpoints. That version appeared during this work. Here the transversal may be any pair, including two interior points. The proof below is independent of the endpoint computations.

The main obstacle at small sizes is that several large counts can each appear feasible separately. A member meeting a given pair in one point has to meet **every** member meeting it in just the other point. This lets us bound how many ordinary intervals can remain present if many nonprogressions hit the same points. We also impose these conditions on the two systems of triples and on the actual smallest sets simultaneously. The finite part uses [layers.py](layers.py) and [small.cpp](small.cpp). Instructions are in §8.

## 1. Parameters and first reductions

Take a counterexample, add the transversal pair, and use [the reduction in §1 of the large-ground proof](TWO-POINTS.md#1-assigning-the-two-points). There is no common point and no other two-element member. In particular each root occurs alone on its side of the pair in some member. Use the following notation.

* Write $`n=N-1`$, $`P(s)=\binom s2`$, $`K(s,j)=P(s)-P(s-j)`$ and $`B=B(N)`$.
* A set that is not an AP is called crooked. Write $`p,q`$ for the two points, called roots. A $`p`$-only member contains $`p`$ and misses $`q`$, and similarly on the other side. A shared member contains both.
* Let $`u,v,c`$ count crooked members that are $`p`$-only, $`q`$-only and shared respectively. Choose the order so $`u\ge v`$. Write $`a+1`$ for the minimum size of a $`q`$-only member and $`b+1`$ for the minimum on the $`p`$-only side, including APs in both minima. Thus $`a,b\ge2`$. In the code $`b=9`$ includes all $`b\ge9`$. When a bound needs an actual minimum member on that side, we allow up to $`n-1`$ points beyond its root or omit the test for this case.
* A slot is a possible AP of size at least three. Write $`A`$ for the number of such APs actually present. The [core lemma](CORE.md) gives $`c\le n-1`$. By [the common point argument](ANCHOR.md), the number of crooked members plus the number of two-element members must exceed $`2n`$.

In particular we need

```math
u+v+c+A\ge B,\qquad u+v\ge n+1. \tag{1}
```

The earlier [finite inequalities](TWO-POINTS.md#8-reproducing-the-finite-inequalities) apply with the earlier parameters $`(a,k,c,X)`$ equal to $`(a+1,k,v,u+c)`$ here. The earlier $`k`$ is the least integer at least two with $`K(n-1,k)\ge v`$, capped at 18. We use the function `unresolved` from [transversal.cpp](transversal.cpp) on single values of $`v`$. The tests used there are the necessary conditions of §§1–6, valid on our ground sizes. There is no use of the infinite-range comparison of §7. Here the step ceiling is at most 25. We continue with every value that survives.

For clarity, the starting range is $`2\le a\le n-1`$ with $`2(a+1)\le n+s`$ for the intersection threshold $`s`$ from [the triples argument](TWO-POINTS.md#the-triples-through-the-first-point), and

```math
0\le v\le\min(K(n-1,a),\lfloor(n-1)(n-2)/a\rfloor).
```

The AP inventory `stock` at $`\min(a,b)`$ bounds $`A`$ since shorter APs have to be shared. We use this in (1).

### How many can meet a minimum member?

Apply [the minimum size lemma](CONTACTS.md#1-dependence-on-the-minimum-size) to $`p`$-only crooked members containing a fixed second point $`x`$. The ground excluding $`q`$ has $`n`$ points. Let

```math
D_b=n-\max(2,b-\max_g\epsilon(n,g)),
```

using zero allowance when $`3b>n`$. The degree at $`x`$ is at most $`D_b`$. If $`i`$ other nonroot points are unavailable, use $`(D_b-i)_+`$. Sum degrees over all possible $`x`$ and also partition these crooked members according to the first point they meet among the $`a`$ nonroot points of a fixed minimum $`q`$-only set. This gives

```math
bu\le(n-1)D_b,\qquad
u\le\sum_{i=0}^{a-1}(D_b-i)_+. \tag{2}
```

For $`18\le n\lt24`$, $`b\ge3`$, $`3b\le n`$ and $`a\ge3`$, save one in the sum by putting a point of distance different from six first. Only two points can have that exceptional distance. Use the exchanged bounds for $`v`$. In the final tests, `Window::contact_limit` uses the actual distances and the further restriction in §6.

## 2. Costs in intrinsic pairs

At a fixed root, an intrinsic pair of a crooked member is a pair of its other points whose AP hull with the root is not contained in the member. Such a pair is private among all members through that root. It is bad, meaning that the triple with the root is not itself an AP. Let $`L_p,L_q`$ be the numbers of intrinsic pairs contributed by the $`u,v`$ exclusive crooked members, respectively. Each shared crooked member costs at least one more at each root.

We use [the intrinsic-pair estimates](TWO-POINTS.md#2-the-intrinsic-pairs-of-a-large-crooked-member) separately on the two exclusive grounds. For example,

```math
L_q\ge\max\{v,(a-1)v-J_n,tv-D(n,t):1\le t\le\min(18,a-1)\}.
```

Here $`J_n`$ bounds isolated incidences and $`D(n,t)`$ is the deficit sum, with the single-pair improvement at $`t=2`$. Also

```math
L_q\le P(n-1),\qquad
(n-4)L_q+P(a)v\le(n-3)P(n-1).
```

Indeed count incidences of nonroot pairs. An intrinsic pair occurs once. Any other pair can occur in at most $`n-3`$ of these crooked members. If it occurs twice, all members containing it include its AP hull with $`q`$, so this follows from the core lemma. Each member contributes at least $`P(a)`$ incidences. Use the corresponding inequalities for $`L_p`$.

One preliminary test combines these costs with [the weighted rectangles (4)](TWO-POINTS.md#weighted-rectangles). In its notation, for any of its listed weights $`w`$ the number of APs through $`p`$ of size at least three, plus $`c`$, is at most

```math
w(P(n)-L_p)+(1-w)(n-1)+\min(E(n,2,w),E(n,b,w)+S(b)).
```

The $`q`$-only APs number at most $`w(P(n-1)-L_q)+E(n,\min(a,18),w)`$. We may minimize these two bounds independently and add $`u+v`$ in (1).

### Using the actual minimum size in every deficit

For $`L_q`$ we additionally use the following refinement (`strengthen` and `lower`). Fix $`1\le t\le a-1`$. A member with fewer than $`t`$ intrinsic pairs has an isolated coordinate by [the graph argument](TWO-POINTS.md#2-the-intrinsic-pairs-of-a-large-crooked-member). The charging scheme of that section assigns this member a private intrinsic pair. We give lower bounds $`e`$ on its actual cost for each type of charge. Each possible charge adds $`(t-e)_+`$ to a deficit sum to be subtracted from $`tv`$.

**Incomplete trace.** For the two minimal grid steps $`dA,dB`$ used in the earlier proof we already have $`e\ge A+B-3`$. Every isolated coordinate $`z`$ is divisible by both steps. In fact the hull of $`z,dA`$ with zero supplies the positive point $`\gcd(z,dA)`$. If it were smaller than $`dA`$, its hull with the original positive isolated coordinate would supply a grid of strictly smaller step dividing $`dA`$, contrary to minimality. Likewise for $`dB`$. Thus at most $`\lfloor n/(dAB)\rfloor`$ nonzero coordinates are isolated. Use

```math
e=\max(A+B-3,\ a-1-\lfloor n/(dAB)\rfloor).
```

Enumerate $`2\le A\lt B`$ coprime and $`dAB\le n`$. Count each charge at most twice, and only once when $`2dAB>n`$ since both signs then cannot fit.

**Complete trace.** As in the earlier proof scale by the grid step $`d`$, put the block at $`[-L,R]`$ and take the first positive point $`y`$ beyond the gap, reflecting as necessary. Write $`g=y-R\ge2`$. For a nonzero block point $`i`$ the pair with $`y`$ is intrinsic if

```math
\gcd(i,y)\lt g\quad\text{or}\quad\gcd(i,y)\mid R+1 .
```

Either condition puts a point of its hull inside the gap. Use the number of such $`i`$ in $`[-L_*,R]`$ with

```math
L_*=\max(a-1-R,\ g\mathbf1_{R\lt g}).
```

The same extension argument applies. The block has $`L\ge g`$ if $`R\lt g`$ by the isolated point. If $`L_*>L`$, there are at least $`a-1-R-L`$ further outside points, each giving an intrinsic pair with a unit of the block. This pays for the extra count.

For each $`2\le y\le n`$ take the minimum of the count and $`a-1`$ separately over $`R=0`$ and $`1\le R\le y-2`$, using $`a-1`$ for an empty range. These two classes charge different private pairs. For each class there are at most $`\min(\lfloor n/y\rfloor,2\lfloor n/a\rfloor)`$ scales and signs together. The second bound holds because all coordinates are multiples of $`d`$ before scaling and the size is at least $`a+1`$. These rules account for every deficient member.

## 3. Charging the progressions through one point

Work on $`[0,n]`$. Reflect as necessary and set $`p=m,\ q=m+r,\ h=n-m-r`$, where $`r\ge1`$. Let $`t`$ be the largest of zero and the starts of the $`q`$-only APs relative to $`p`$. Then $`0\le t\le r`$. All APs of size at least three span the absolute position $`p+t`$ between their endpoints. Indeed this is automatic for those through $`q`$ by the definition of $`t`$, and if $`t>0`$ every member through $`p`$ must meet a $`q`$-only AP starting at $`p+t`$. In particular, even crooked $`p`$-only members must reach this far. No analogous end condition is imposed on crooked $`q`$-only members.

The code loops over all $`(m,r,t)`$. The following counts are made in **both** orientations. For the other orientation use $`(h,r,r-t)`$ and interchange the two roots and their parameters for the AP calculation.

At $`p`$ the number of bad pairs is

```math
R_p=P(n)-\lfloor m/2\rfloor-\lfloor(n-m)/2\rfloor-\min(m,n-m).
```

This removes exactly the three ways to complete an AP triple through $`p`$. Fix a step $`d`$ with $`2d\le n`$. An AP through $`p`$ at this step has normalized label $`(i,j)`$ and points $`p+dz`$ for $`-i\le z\le j`$. Thus

```math
0\le i\le\lfloor m/d\rfloor,\qquad
\lceil t/d\rceil\le j\le\lfloor(n-m)/d\rfloor,\qquad i+j\ge2.
```

It is shared precisely when $`d\mid r`$ and $`j\ge r/d`$. Otherwise require $`i+j\ge b`$. Count the $`q`$-only slots in the reversed coordinates using $`a`$ in place of $`b`$. At each step not dividing $`r`$, the $`p`$ and $`q`$ systems cannot both occur since their residues are distinct. At a dividing step count shared slots only once.

### A price at a single root

For $`0\le w\le1`$ let $`F_d(w)`$ bound the number of actual slots through $`p`$ at step $`d`$ minus $`w`$ times the number of distinct **primitive bad pairs** they cover. Here primitive means that the two nonzero indices have gcd one. Such pairs have physical gcd $`d`$ from $`p`$, hence are disjoint across steps. They cannot be intrinsic at $`p`$. Write $`Q_d`$ for the unweighted number of available $`q`$-only slots. Put

```math
F(w)=\sum_{d\mid r}(F_d(w)+Q_d)
  +\sum_{d\nmid r}\max(F_d(w),Q_d),
```

with both sums restricted to $`2d\le n`$. We must have

```math
B\le u+v+n-1+F(w)+w(R_p-L_p-n+1). \tag{3}
```

Indeed the available primitive pairs number at most $`R_p-L_p-c`$. Add $`u+v+c`$ and use $`c\le n-1`$ since the coefficient of $`c`$ is $`1-w`$.

Here are the details of the computation of $`F_d`$. Let $`\psi(k)`$ count primitive bad pairs on $`[1,k]`$ and let $`M(x,y)`$ count the $`z\in[1,y]`$ for which $`\{-x,z\}`$ is primitive and bad. Use $`M(0,y)=0`$. In $`\psi`$ exclude the pair $`\{1,2\}`$ and in $`M`$ exclude $`(x,z)=(1,1)`$.

Let $`I,J`$ be the largest two extents of the selected slots, attained separately, and $`l=\lceil t/d\rceil`$. The same-side charge is $`w(\psi(I)+\psi(J))`$. For each $`0\le x\le I`$ let $`C_x(y)`$ be the number of allowed labels $`(x,j)`$ with $`l\le j\le y`$. Use the upper bound

```math
\sum_{x=0}^I \max_{l\le y\le J}\{C_x(y)-wM(x,y)\}
   - w(\psi(I)+\psi(J)). \tag{4}
```

If some label of first extent $`x`$ is selected, take its largest second extent. Otherwise the AP attaining $`I`$ still covers the mixed pairs in this row up to $`l`$, so $`y=l`$ suffices. Maximize over $`I,J`$ and allow value zero for the empty choice. Initially the allowed $`j`$ form a suffix starting at a threshold nonincreasing in $`x`$. Thus in (4) it suffices to compare the empty contribution $`-wM(x,l)`$ and the contribution at $`J`$. Each additional label costs at most $`w\le1`$. The pair $`(I,J)`$ must itself be allowed because it dominates every selected label. This is `Direction`. After individual labels are excluded we use the full prefix maxima without requiring $`(I,J)`$ to be allowed, in `Window::fee`.

### Reserving a step

Also use a version of (3) with $`u`$ in place of $`L_p`$. If some $`q`$-only AP has step not dividing $`r`$, take the first such step $`d`$ in increasing order. Reserve all bad pairs among the nonzero multiples of $`d`$ about $`p`$. Their number is given by the formula for $`R_p`$ with arm lengths $`\lfloor m/d\rfloor,\lfloor(n-m)/d\rfloor`$.

Every crooked member through $`p`$ has an intrinsic pair outside the reservation. In fact it meets this $`q`$-only AP so has a coordinate not divisible by $`d`$ relative to $`p`$. In the [least-absolute-value argument](TWO-POINTS.md#2-the-intrinsic-pairs-of-a-large-crooked-member), a least nonzero point forms intrinsic pairs with all points outside its consecutive block, and there is at least one such point. If all intrinsic pairs were reserved, both that least point and all outside points would be multiples of $`d`$, as would the whole block. Also no actual AP through $`p`$ has step divisible by $`d`$, so its primitive pairs are unreserved.

Accordingly in (3) subtract $`w`$ times the reservation size, force the $`p`$ option at earlier nondividing steps and the $`q`$ option at $`d`$. Maximize over possible first steps and the case of none, when there is no reservation and all nondividing steps take the $`p`$ option. This gives `Direction::V`.

## 4. Charging both roots on the ordinary intervals

An ordinary interval has step one. Now charge **all** covered bad pairs on these intervals, allowing separate weights $`w_p,w_q\ge0`$ with $`w_p+w_q\le1`$. Other steps receive no charge. The budget for each root is still $`R_p-L_p-c`$ or $`R_q-L_q-c`$. We describe the upper bound in `Ordinary` on the number of ordinary slots selected minus both charges, including a correction for the upper bound on $`c`$.

Write $`\phi(k)=P(k)-\lfloor k/2\rfloor`$ for the same-side bad pairs on one arm of length $`k`$. For a mixed row let $`M_1(x,y)=y-\mathbf1_{x\le y}`$ for $`x>0`$ and zero for $`x=0`$. These are the ordinary versions of $`\psi,M`$.

If there is no shared ordinary interval, apply (4) separately at the two roots using $`\phi,M_1`$ and only exclusive slots. For $`p`$ these have labels $`(x,y)`$ with $`t\le y\le r-1,\ x+y\ge b`$. The reversed rule uses $`r-t,a`$.

Otherwise the union of the shared ordinary intervals is $`[p-i,q+j]`$ for some $`0\le i\le m,\ 0\le j\le h`$. By the [ordinary interval lemma](CONTACTS.md#3-ordinary-intervals-through-both-points),

```math
c\le c_*=\min(n-1,w(r)(m+h-i-j)),
```

where $`w(r)`$ is the divisor antichain bound of that lemma. Use the following accounting.

* For $`p`$ let $`I\ge i`$ be the largest outward extent of all ordinary intervals through it. Pay $`w_p\phi(I)`$. In row $`0\le x\le i`$ count all possible exclusive labels, numbering $`A_x=(r-\max(t,b-x))_+`$, and pay $`w_p M_1(x,r)`$ since the interval attaining $`i`$ covers at least that much. For $`i\lt x\le I`$ take the larger of $`-w_p M_1(x,t)`$ and $`A_x-w_p M_1(x,r-1)`$ by the suffix argument of §3. Maximize over $`i\le I\le m`$. This is `wing`, which computes all maxima by a backwards pass.
* Do the same for $`q`$ with $`h,j,r-t,a,w_q`$. The opposite arms have lengths $`r+j`$ and $`r+i`$ respectively. Pay $`w_p\phi(r+j)+w_q\phi(r+i)`$.
* For the shared slots sum one over $`0\le x\le i,\ 0\le y\le j`$ except $`(0,0)`$ when $`r=1`$. At each interior label $`x,y>0`$ subtract
  $`w_p\mathbf1_{x\ne r+y}+w_q\mathbf1_{y\ne r+x}`$. This charges its pair of endpoints at each root where bad. The mixed pairs are new since they go beyond the opposite root, and distinct within each account. The net value is nonnegative, so we can include every label.
* Subtract $`(1-w_p-w_q)(n-1-c_*)`$ for the saving on shared crooked members.

Maximize over these choices including the case of no shared interval. Add the unweighted count for $`d\ge2`$ from §3, and then

```math
u+v+n-1+w_p(R_p-L_p-n+1)+w_q(R_q-L_q-n+1).
```

The result must be at least $`B`$. All prices for §§3–7 are given explicitly by `levels` and `rates` in twentieths. The code sometimes moves the difference $`R_p-P(n)`$ and its counterpart to the ordinary interval calculation.

## 5. The two systems of triples

Project the $`p`$-only triples to edges of a graph on the $`n-1`$ points outside the roots. Include **all** triples here, whether crooked or APs. Let $`k_p`$ bound their number. Similarly obtain $`k_q`$. We give the estimates in one orientation.

If $`b>2`$ there are no such edges. Otherwise each edge meets all $`v`$ crooked members on the other side, so we may set the edge bound to zero when $`v`$ exceeds (2) applied with two contacts. Also the $`a`$ nonroot points of a minimum $`q`$-only member cover the graph, giving $`K(n-1,a)`$ as an edge bound.

Write $`d_x`$ for the number of $`q`$-only crooked members containing vertex $`x`$, so $`d_x\le D_a`$. For the degree $`t_x`$ in the graph, use the trivial bound $`n-2`$ until $`v\ge D_a+2`$. Then all $`v-d_x\ge2`$ such crooked members missing $`x`$ contain $`q`$ and all its neighbors. If $`t_x>0`$ they contain the AP hull of these $`1+t_x`$ points, by taking pairwise intersections. They are on a ground of size $`n-1`$ after deleting $`p,x`$. The core lemma gives

```math
t_x\le n-2-v+d_x\le n-2-v+D_a.
```

Use the resulting maximum degree bound $`\Delta_p`$ to bound the number of edges by both $`a\Delta_p`$ and $`(n-1)\Delta_p/2`$. When $`v\ge n`$ also use $`t_x\le\Delta_p d_x/D_a`$ and $`\sum d_x\le P(n-1)+J_n+v`$ from the intrinsic-pair graph argument. With an unspecified large minimum, replace the cover size in these bounds by $`n-1`$, retaining the degree bound from the known lower bound on the minimum.

### Simultaneous bounds

The two graphs are cross-intersecting. A pair of disjoint edges in one restricts the other to a four-cycle. If at least three edges of that cycle occur, they include two disjoint edges. If one graph has two intersecting edges, the other is supported on their common vertex and the single edge joining their other endpoints. Finally a pairwise intersecting graph of at least three edges is a star or triangle. A triangle restricts the other graph to the same triangle.

Consequently it suffices to cap the two edge bounds componentwise by one of

```math
(\infty,1),\quad (1,\infty),\quad (4,4),\quad
(\Delta_p+1,2),\quad(2,\Delta_q+1),\quad(\Delta_p,\Delta_q).
```

The code uses `cross_limits`. Where the actual minimum is three the corresponding graph is nonempty. The first coarse rejection may allow empty graphs.

### Returning AP triples separately

Let $`s_p`$ bound the number of $`p`$-only crooked members of size at least four with just one intrinsic pair. We use the [single-pair classification](HOLES.md#long-nonprogressions). Relative to $`p`$ the three patterns, besides zero and up to signed scaling, are

```math
\{-2,1,2\},\qquad \{1,2,4\},\qquad \{1,2,3,4,6\}.
```

Enumerate possible scales in the ground, excluding $`q`$, imposing the minimum size and requiring reach to $`p+t`$ on the left-root side. Count the last two patterns at most once together per signed scale by containment. Before the position is known one may always take $`\lfloor n/2\rfloor+\lfloor n/4\rfloor`$.

If $`e_p`$ of the $`p`$-only triples are APs, at most $`k_p-e_p`$ of the $`u`$ crooked members are triples. Thus

```math
L_p\ge 2u-k_p+e_p-s_p. \tag{5}
```

With the AP slots of §3 left intact use (5) with zero in place of $`e_p`$. In a second application of (3) remove **all exclusive AP triples** from the slots on both sides, equivalently replacing $`a,b`$ by $`\max(3,a),\max(3,b)`$ in the slot counts only. Shared triples stay in place. Add $`e_p+e_q`$ back on the right of (3), now using (5) in full.

Each added AP triple raises the charge in (5) by at most one and has price at most one, so the right side is nondecreasing in either added count. We may use upper bounds $`h_p,h_q`$ for $`e_p,e_q`$. For $`h_p`$ take the least of $`k_p`$, the number of available exclusive AP triples and $`3a`$. Each such triple must hit the fixed $`a`$-point cover, and at most three AP triples can contain a specified pair. Apply the reverse rule for $`h_q`$. In all applications of (5) retain the other intrinsic-pair lower bounds by taking the maximum.

## 6. Restricting slots using contacts

The remaining tests work with the following common choice of allowed slots. For every prime $`\ell`$ let $`z_\ell=\ell^{1+\nu_\ell(r)}`$. Use the powers $`z_\ell\le n/2`$. Each power can be assigned to one root so that any actual AP of step divisible by that power uses its assigned root. Indeed APs at the two roots using that power cannot meet since $`z_\ell\nmid r`$. Every step not dividing $`r`$ has at least one such power. Enumerate all assignments, allowing a slot when all powers dividing its step agree with its root. At a dividing step all earlier options remain allowed.

Reapply the price inequalities for this assignment. For (3) this sums the allowed contributions at each step. In §4 replace the unweighted count for nonordinary steps by the number allowed. In the code `Position` does this by subtracting the lost nonordinary slots. Until the assignment is fixed, §3 allows whichever alternative is larger at each nondividing step separately.

### Reach and capacity

Here and in §7 we describe the tests for $`p`$-only witnesses against the $`q`$-only system. They are also made in reverse. The absolute cut $`p+t`$ stays fixed, and **only crooked members at the left root** need to reach it.

For second point $`x`$ let $`D_q(x,i)`$ bound the number of crooked $`q`$-only members through $`x`$ after excluding $`i`$ further points. Use [§1 of the contact lemmas](CONTACTS.md#1-dependence-on-the-minimum-size) with $`g=\lvert x-q\rvert`$ on the $`n-i`$ point ground, together with the original core bound and a lower cutoff at zero.

If this root and $`x`$ are both strictly left of the absolute cut, these members must meet the set $`T`$ of points at or beyond the cut other than the opposite root. Apply [§2 of the contact lemmas](CONTACTS.md#2-a-set-that-every-row-must-meet) with the hulls avoiding the opposite root. Use the resulting upper bound as well. This is `touch`.

A $`p`$-only set $`W`$ must meet all $`v`$ crooked members in question. List the points of $`W\setminus\{p\}`$ in any order $`x_0,\ldots,x_{s-1}`$. We must have

```math
v\le\sum_{i=0}^{s-1}D_q(x_i,i). \tag{6}
```

We sort by nondecreasing initial bound, and for two points can also check both orders. This test applies to **any** such member, so we can strike an exclusive AP slot that fails it. The later code `include` does this on the slots of size at least four, in both directions. For shared slots the test is omitted.

### Cost of a triple

Let $`G_x(j)`$ bound the number of ordinary $`q`$-only slots of size at least four through $`x`$ that can be present if at least $`j`$ crooked $`q`$-only members contain $`x`$. Take the maximum over possible intervals $`[s,z]`$ through $`q,x`$ avoiding $`p`$ with

```math
j\le w(\lvert q-x\rvert)\big(n-(z-s+1)\big),
```

including the option of zero slots. For each such interval count all eligible ordinary $`q`$-only slots through $`x`$ that are contained in it. Indeed we can take the union of the actual intervals and use [§3 of the contact lemmas](CONTACTS.md#3-ordinary-intervals-through-both-points). In the code `g[x][j]` stores this bound. A two-dimensional prefix sum counts the eligible intervals by endpoints.

For a possible $`p`$-only triple $`\{p,x,y\}`$ first require (6). All $`q`$-only slots missing $`x,y`$ are lost. Count this loss on the fixed list of exclusive AP slots of size at least four, including every step. Assign each of the $`v`$ crooked members to one of the points it contains. If $`j`$ are assigned to $`x`$ and $`v-j`$ to $`y`$, these counts must obey their individual degree bounds. At least

```math
\max\{G_x(0)-G_x(j),\ G_y(0)-G_y(v-j)\}
```

**additional** slots are lost. These slots contain at least one of $`x,y`$, so there is no double count with the first loss. Minimize over the allocations and add the first loss, disallowing the triple if no allocation works. This is `Window::cost`.

Suppose exactly $`i`$ slots of size at least four on the $`q`$-only list are absent. Then $`k_p`$ can be reduced to the number of candidate triples costing at most $`i`$, if smaller. Count only triples reaching the cut when required. Reduce $`h_p`$ as well by counting available AP triples among them. On the right of (3) priced at $`p`$, with exclusive triples returned separately, subtract $`i`$ since those $`q`$-only slots entered unpriced. Recheck (5) with the reduced counts. The loop `side` tries all relevant $`i`$ by accumulating the two counts in order of cost. This test is needed only if the $`p`$-only minimum is three.

## 7. Requiring actual witnesses

For $`b\le6`$ enumerate every $`p`$-only set $`W`$ of size $`b+1`$. At least one must pass all tests below. Likewise for $`a\le6`$ on the opposite side. The two witnesses are tested independently, which may allow extra possibilities. For $`n\le19`$ and the same cutoffs, also require at least $`u`$ distinct crooked $`p`$-only sets of any allowed size passing these tests, and $`v`$ in reverse. This last test uses only the necessary conditions on individual sets.

The code is `Window::possible`. Reject a progression witness unless it is an available slot, check the reach condition for the left root, and impose (6). For an AP slot $`S`$ of size at least four that is exclusive to either root, discard it if it fails its own contact bound (6) or $`S\cap W`$ is not a nonempty AP. For a shared AP of size at least three check the intersection condition only. If $`W=S`$ this still permits the slot.

Here are the numerical tests in detail. Throughout, use (3) with the fixed step assignment and exclusive AP triples added separately. Put

```math
T=B-(u+v+n-1)-h_p-h_q.
```

For any proposed intrinsic cost $`L`$ at $`p`$ define the slack

```math
\sigma_p(L)=\min_w \{F(w)+w(R_p-L-n+1)-T\}. \tag{7}
```

Use the same convention at $`q`$. A negative slack is impossible for a valid upper bound on the right of (3). At $`p`$ use the intrinsic lower bound $`L_p^*`$ from §2 strengthened by (5) with $`e_p=h_p`$. This convention is valid with the corresponding added triple allowance, by monotonicity in §5. The floor of $`\sigma_p(L_p^*)`$ bounds the number of lost $`q`$-only slots of size at least four, before any witness restrictions. This is `limit`.

Write $`d_q`$ for the number of discarded $`q`$-only slots of size at least four and $`d_p`$ for the analogous count. Also let $`s`$ be the positive part of $`h_q`$ minus the number of available $`q`$-only AP triples meeting $`W`$. In (7) at $`p`$ the total loss is at least $`d_q+s`$. Reject if it exceeds `limit`.

For $`x\in W\setminus\{p\}`$ let $`o_x`$ be the number of ordinary $`q`$-only slots of size at least four through $`x`$ left after discarding. If the crooked degree at $`x`$ is $`j`$, we must have

```math
o_x-G_x(j)\le\lfloor\sigma_p(L_p^*)\rfloor-d_q-s.
```

Indeed the left side counts a lower bound on further missing slots. Take the greatest allowable $`j\le D_q(x,0)`$ for each $`x`$. Their sum must be at least $`v`$.

### Repricing the compatible slots

Define $`\sigma_p^W(L)`$ as in (7), recomputing the priced part of $`F`$ using only the surviving slots **through** $`p`$ in (4), keeping the full unpriced $`q`$-only list of size at least four. Thus we still have to subtract $`d_q`$ from this slack. Likewise for $`\sigma_q^W`$. This is the role of `Window::fee`, which returns the priced part of the slack, with the other list added back by the caller.

Use $`\sigma_p^W(L_p^*)\ge d_q+s`$. In (5) at $`q`$ we can now restrict the count $`s_q`$ of exceptional patterns to those having nonempty AP intersection with $`W`$, since these rows and $`W`$ are on opposite sides. Denote this new count by $`s_q^W`$ and let $`L_q^0`$ be the lower bound before the position-dependent use of (5).

If $`k_q=0`$ use $`\sigma_q^W(\max(L_q^0,2v-s_q^W))\ge d_p`$. Otherwise the $`q`$-only minimum is three. Let $`i`$ be the number of absent $`p`$-only slots of size at least four. It is between $`d_p`$ and the smaller of the full list size and $`\lfloor\sigma_q^W(L_q^0)\rfloor`$. As in §6, reduce $`k_q,h_q`$ to $`k',h'`$ using triple costs at most $`i`$, this time also requiring that each candidate $`q`$-only triple meet $`W`$. An intersection has size at most two here, so meeting suffices. Cap $`h'`$ by $`k'`$ and require $`k'\ge1`$. At least one $`i`$ must allow

```math
\begin{aligned}
 \sigma_p^W(L_p^*)&\ge d_q+h_q-h',
\\ \sigma_q^W(\max(L_q^0,2v-k'+h'-s_q^W))&\ge i+h_q-h'.
\end{aligned} \tag{8}
```

The terms $`h_q-h'`$ occur because the original $`T`$ used $`h_q`$. In particular the second inequality pays for removing triple slots while allowing for the corresponding change in intrinsic cost. This finishes the description of the witness tests.

## 8. Reproduction

Run from this directory, which also contains [transversal.cpp](transversal.cpp). The include guard around its `main` allows reuse of its inequalities without running its large-range driver.

```sh
python3 layers.py
g++ -O3 -std=c++17 small.cpp -o /tmp/erdos272-small
/tmp/erdos272-small
```

The layer check prints the five entries described in [CONTACTS.md](CONTACTS.md). The C++ program needs no input and uses integer arithmetic. In `Group` the tuple $`(n,a,b)`$ is fixed. All surviving $`(u,v)`$ with their initial costs are grouped together. The inexpensive initial rejections take the most favorable value over those pairs for each price, so cannot remove a feasible pair. The remaining tests return to individual pairs. In the code the local names `p,q` in loops over these **counts** denote intrinsic lower bounds. In `Window` they are the actual point coordinates. The mirrored AP calculation always takes the outward extent first.

The unweighted slot count uses the number of pairs $`0\le i\le x,\ l\le j\le h,\ i+j\ge k`$ by subtracting a triangle clipped to the rectangle. Concretely for $`h\ge l`$ the subtracted count is

```math
P_+(k-l+1)-P_+(k-l-x)-P_+(k-h)+P_+(k-h-x-1),
```

where $`P_+(z)=0`$ for $`z\lt2`$ and otherwise equals $`P(z)`$. For each position that passes this test the code also compares the count with the direct row sum at price zero. A set of points in the witness tests is represented by a 64-bit mask. For two or more points let $`g`$ be the gap between the first two. The set is an AP exactly when intersection with its shift by $`g`$ has one fewer point, since there is then just one chain. Singletons pass and empty sets fail.

The run gives

```text
n=15..50: 13912 ranges after TWO-POINTS, 1980963 count pairs
19204114 positions, 3426099 past inventory, 106679 joint tests, 5324 positions to refine
1736960 labelled count pairs, 125636 initial triple tests, 7194 minimum tests, 13 further counts
No surviving case.
```

Here the first number counts the surviving $`(n,a,v)`$ triples. Positions include $`n,a,b,m,r,t`$. The 13 final referrals are to the count of individual crooked sets in §7. A surviving case would cause the program to print its parameters and abort. Every counterexample would supply the parameters, step choices, triple counts and witnesses used in these necessary tests. This excludes the full remaining range and proves the theorem.

The finite checks are by the author. The programs use direct enumeration and necessary inequalities. This is a written, computer-assisted proof without independent review or Lean verification.
