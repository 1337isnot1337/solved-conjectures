# Fibonacci maximum for a binary block with two extra weights

The theorem and executable induction are described in the final section. We use the normalization $F_0=0$, $F_1=1$. A flippable pair consists of two disjoint subsets that are consecutive in the subset-sum order after every common translate by unused coordinates.

## Exact restricted case with one extra weight

Let the fixed weights be $1,2,\ldots,2^{m-1}$, and set $N=2^m$. Let $t>0$ make the combined sums tie-free. For $t<N-1$ put $d=\lfloor t\rfloor$, and let $C_m(d)$ be the number of $m$-bit integers $x$ for which $x+d<2^m$ and $x$ and $x+d$ have disjoint set bits. The exact flippable score is
```math
C_m(d)+C_m(d+1)+\#\{0\le h\lt m:2^h\ge N-d\}.
```

The two copies interleave with spacing less than one between crossing endpoints. A crossing pair has index difference $d$ or $d+1$, and adding a common translate preserves that difference. Each translate remains at distance less than one. No third point can intervene, since each copy has unit spacing and the endpoints are in different copies. Thus every disjoint crossing edge contributes exactly one flippable pair. The crossing count is $C_m(d)+C_m(d+1)$.

In the binary order the only flippable pairs are the pairs with masks $2^h-1$ and $2^h$ for $0\le h<m$. Indeed any disjoint adjacent binary masks have this form, and every common translate remains consecutive. For the orbit at $h$, the greatest upper endpoint of an unshifted translate is $N-2^h$. The least lower endpoint of a shifted translate is $t+2^h-1$. An unshifted edge is obstructed precisely when its upper endpoint exceeds $t$. A shifted edge is obstructed precisely when its lower endpoint is less than $N-1$. Consequently the entire orbit survives precisely when $t>N-2^h$, giving the last term. If $t>N-1$, the two copies are separate and the score is $m+1$, from the old orbits and the single edge between the copies.

**The maximum over $t$ is exactly $F_{m+2}$.** For $d<N/2$, no old orbit survives, and the maximum $F_{m+2}$ of the two adjacent Stern counts is attained in this half. One may choose the first binary update giving $(1,1)$ and then always update the smaller coordinate in the adjacent-count pair. For $N/2\le d<N-1$, set $\ell=\lceil\log_2(N-d)\rceil$. The $m-\ell$ top bits of both $d$ and $d+1$ are all ones. Those bits leave the no-carry count unchanged in the binary shift recurrence, so the crossing count is at most $F_{\ell+2}$. There are exactly $m-\ell$ surviving old orbits. Since each Fibonacci increment from $F_2$ onward is at least one, the combined score is at most $F_{m+2}$. The separate-copy case satisfies the same inequality. This proves Searles’ predicted bound for this weight family.

## Arbitrarily many extra weights

Let the $m$ binary weights be $1,2,\ldots,2^{m-1}$, put $N=2^m$, and assume all subset sums are distinct. Each subset of the extra weights specifies a copy of the grid $0,1,\ldots,N-1$, translated by that subset's sum.

**It suffices to test the common translates that use no binary weights.** To see this, fix a disjoint pair and a common translate on the extra coordinates. The possible binary translates have indices $c$ between $0$ and $C$, where $C$ is the sum of all unused binary weights. Fix any grid with offset $h$. A point on this grid can intervene between the pair's endpoints after translation by $c$ only if its index is $z+c$, where $z$ is an integer satisfying $x<h+z<y$ for the endpoints $x<y$ at $c=0$. For each such $z$, the point intervenes precisely for $-z\le c\le N-1-z$. This interval has length $N-1\ge C$. If it intersects $[0,C]$, it must contain at least one endpoint. Thus it suffices to check $0$ and $C$. Complementing both subsets in the full ground set reverses the order, swaps the disjoint sides, and takes the translation at $C$ to the translation at $0$ with complementary unused extra coordinates. The checks at $0$ for all common extra subsets therefore cover the checks at $C$ as well.


For a pair in different extra grids, put their offsets in increasing order and let their difference be $\delta$. If $\delta>N-1$, the only candidate uses the final index of the earlier grid and the first of the later grid. If $0<\delta<N-1$, the grids overlap and every crossing adjacency has gap less than one. In fact, if an endpoint in the earlier grid precedes one in the later grid by more than one, either its successor or the later endpoint's predecessor intervenes. Both of those neighbors can be absent only at the final and first indices, respectively, which in the overlapping case occur in the reverse order. If the later grid supplies the smaller endpoint, its successor and the earlier grid's predecessor cannot both be absent, since that would put the largest subset sum in the later grid before the smallest in the earlier grid. Equality of the gap with one would force a tie between the grids. Hence the earlier grid's index minus the later grid's index is either $\lfloor\delta\rfloor$ or $\lceil\delta\rceil$.

For either index difference $d$, write the indices as $a+d$ and $a$. At each common extra translate, the candidate endpoints have the form $a+x$ and $a+y$, with $x<y$ fixed. For each potentially intervening grid, the indices $a$ that it blocks form an interval of length at least $N-1$, if any. Indeed an integer index $z$ in the open gap at $a=0$ blocks the interval $[-z,N-1-z]$. For gaps shorter than one, there is at most one such $z$ for each grid. The feasible interval $0\le a\le N-1-d$ has length at most $N-1$, so excluding a blocking interval can only shorten it at one end or remove it entirely. Intersect the restrictions across grids and common extra translates, then count the $a$ in the resulting interval with $`a\mathbin{\&}(a+d)=0`$.

The prefix count $P(d,X)$ of those disjoint indices in $[0,X]$ satisfies

```math
P(2r,X)=P(r,\lfloor X/2\rfloor),\qquad
P(2r+1,X)=P(r,\lfloor X/2\rfloor)+P(r+1,\lfloor(X-1)/2\rfloor).
```

The first recurrence forces the low bit of $a$ to be zero. The second recurrence takes the low bit of $a$ to be zero or one, respectively. The initial values are $P(d,X)=0$ for $X<0$ and $P(0,X)=1$ for $X\ge0$. With memoization, at each halving depth the possible difference parameters are the floor and ceiling of the original difference divided by that power of two. The bound arguments also take at most two adjacent values. Thus one prefix query has $O(m)$ states. The implementation also checks the at most $m$ same-grid pairs, since disjoint pairs in a common extra grid must both have empty extra subset.

## Separated copies

Two regions satisfy the Fibonacci bound in every dimension by reducing to the one-extra formula. When $u>t+N-1$, the subsets excluding $u$ and those including $u$ form two separated copies of the binary-plus-$`t`$ order. Each old pair stays flippable, and just one new pair appears at the boundary. When $t>N-1$, the grids at $0$ and $t+u$ are separated from the two middle grids at $t$ and $u$. The unique crossings at the two outer boundaries are common translates of the same disjoint pair, using the final binary index on one side and the extra weight $t$ alone on the other. Inside the middle two grids the count with distinct extra subsets is the crossing count of the one-extra order of shift $u-t$. Old binary pairs must pass the checks in both middle grids, which gives exactly the surviving binary pairs in that same one-extra order. The total is therefore one more than the one-extra count at $u-t$. Both regions have at most $F_{m+2}+1\le F_{m+3}$ pairs.

## Two extra weights with the smaller below one

**For $0<t<1$ and $u\ge t$, the maximum is exactly $F_{m+3}$ in every dimension.** Normalize the smallest binary weight to one. Write $L=N-1$, $u=k+r$ for integer $k$ and $0<r<1$, and name the four grids $A,B,C,D$ in offset order $0,t,u,u+t$. We may perturb within any strict order to avoid $r=0$, $r=t$ and $r=1-t$. If $k\ge N$, then $u>t+L$ and the separated case applies.

If $r<\min(t,1-t)$, replacing $(t,r)$ by $(1/2,1/4)$ leaves $\lfloor t\rfloor$, $\lfloor u\rfloor$, $\lfloor u-t\rfloor$ and $\lfloor u+t\rfloor$ unchanged. If $r>\max(t,1-t)$, the replacement is $(1/2,3/4)$. These floors determine all comparisons to integer differences of binary indices. In both cases the weight $1/2$ extends the binary block to $m+1$ weights at spacing $1/2$, so the exact one-extra bound now applies. Taking $t=1/2$ also proves attainment, by choosing a maximizing extra shift in the one-extra formula for that enlarged block. The maximizing shift may be chosen greater than its unit spacing if $m+1\ge 3$: the two Stern entries at $d=0$ have sum $m+2<F_{m+3}$. For $m=1$, the weights $(1/2,1,3/2+1/4)$ give the required three.

In the two remaining regions we can count directly. Use $X_j$ for index $j$ of grid $X$, and use bin $i$ for $[i,i+1)$. An $A,B$ candidate requires the matching $C,D$ edge after translation by $u$. Likewise an $A,C$ candidate requires the matching $B,D$ edge after translation by $t$. Pairs between $A,D$ or between $B,C$ have no unused extra weight. The grid criterion accounts for all binary translates. In both regions two points of $A$ at successive binary indices have a point of $B$ between them, so no same-grid flippable pair contributes.

**When $t<r<1-t$**, bin $i$ has the available entries of
$(A_i,B_i,C_{i-k},D_{i-k})$ in this order. The $B,C$ edges occur in the common bins and contribute $C_m(k)$. The $A,D$ edges go from $D_{i-k}$ to $A_{i+1}$ and contribute $C_m(k+1)$. There is no $A,C$ edge because either $B$ or $D$ intervenes. Within a bin, $A_j,B_j$ is disjoint only for $j=0$, and the matching $C_0,D_0$ survives. Between bins, the possible $B_j,A_{j+1}$ edge needs $j<k$ to avoid $C,D$. Its translate $D_j,C_{j+1}$ needs $j+k+1>L$ to avoid $A,B$ in the next bin. Disjoint consecutive indices require $j=2^h-1$ with $0\le h<m$. The total is

```math
1+C_m(k)+C_m(k+1)+\#\{h:0\le h\lt m,\ N-k\le 2^h\le k\}.
```

For $k<L$, this is at most one more than the one-extra count at shift floor $k$. For $k=L$ it is $m+2$.

**When $1-t<r<t$**, we have $k\ge 1$ since $u\ge t$. Bin $i$ has the available entries of $(A_i,D_{i-k-1},C_{i-k},B_i)$ in this order. The $B,C$ and $A,D$ edges occur in common bins and contribute $C_m(k)$ and $C_m(k+1)$. An $A,C$ edge occurs only at bin $k$, where $D$ has yet to start. Its translate $B_k,D_0$ survives exactly when $k=L$, because otherwise $A_{k+1}$ intervenes. The within-bin disjoint candidate $A_0,B_0$ is blocked after translation by $u$ because $B_k$ intervenes between $C_0$ and $D_0$. All between-bin edges $B_j,A_{j+1}$ survive translation by $u$, since $D_j,C_{j+1}$ are consecutive within the same bin. The total is

```math
m+C_m(k)+C_m(k+1)+\mathbf 1_{k=L}.
```

For $k<L$ use $C_m(k)+C_m(k+1)\le F_{m+2}$ and $m\le F_{m+1}$. For $k=L$ the total is again $m+2\le F_{m+3}$.

## The larger extra weight exceeds the binary span

Suppose $u>L=N-1$, with $t<L$ and $\delta=u-t<L$ by the separated cases. Continue to write $A,B,C,D$ for the grids at offsets $0,t,u,t+u$. No $A,D$ edge can occur because the final point of $B$ lies strictly between the final point of $A$ and the first point of $D$. Any $A,C$ edge must be the boundary edge $A_L,C_0$, so it contributes at most one pair. If that edge occurs, choose the last point of $B$ preceding $C_0$. It exists since $t<u$, and its index and the index $0$ of $C_0$ are disjoint. They are adjacent in the order restricted to $B,C$, yet $A_L$ lies strictly between them in the full order. Thus the $B,C$ crossing count loses at least one pair whenever the $A,C$ count contributes one.

The remaining crossing counts are bounded by the unrestricted two-grid counts for $A,B$ and $B,C$. The same-grid pairs are old binary pairs. Their number is bounded by the surviving old pairs in **either** of those two-grid restrictions. For $B,C$ this follows by restricting all copies of an old pair translated by $t$ or by $u$, with every allowed binary translate. The bound via $A,B$ follows by using the translates with neither extra weight and with $t$.

If either $t$ or $\delta$ is at least $N/2$, assign all the old pairs to the two-grid bound for the other shift. The one-extra result bounds that total by $F_{m+2}$. For the larger shift, crossing adjacencies have index differences $d,d+1$ where $d$ is the floor of the shift. Both differences have their leading bit set. For disjoint indices this bit has to belong to the larger index, so dropping it reduces the two crossing counts to consecutive shift counts on $m-1$ bits. Their sum is at most $F_{m+1}$. This gives $F_{m+3}$ after the $A,C$ count and the lost $B,C$ crossing are accounted for.

If both shifts are below $H=N/2$, then $u=t+\delta>N-1$ puts both floors at $d=H-1$. The low-bit recurrence below gives $C_m(H)=1$ and $C_m(H-1)=m$ by induction from $m=1$. Thus each two-grid restriction has $m+1$ crossings. No old binary pair survives the $A,B$ restriction.

The disjoint crossing $A_d,B_0$ fails after translation by $u$. Indeed, $B_L$ lies between $C_d$ and $D_0$ since $B_L-C_d=H-\delta>0$ and $D_0-B_L=u-L>0$. Hence $A,B$ contributes at most $m$. The preceding compensation bounds $A,C$ and $B,C$ together by $m+1$. The total is at most $2m+1\le F_{m+3}$, with equality in the numerical bound for $m=1,2$ and subsequent Fibonacci increments at least two. This proves the two-extra bound whenever $u$ exceeds the binary span.

**The bound is attained in this region for every $m\ge2$.** Put $p=\lfloor 2N/3\rfloor$ and $q=\lfloor N/3\rfloor$ and take $t=p+3/4$ and $u=N+1/2$. Since $p+q=N-1$, the middle shift is $\delta=q+3/4$. Every crossing adjacency in the $A,B$ restriction is shorter than one, so $C$ and $D$ cannot interfere: $C_0\ge A_L+1$. Its extra translate in $C,D$ is also protected by $D_0\ge B_L+1$. Likewise every crossing adjacency in $B,C$ is protected by $C_0\ge A_L+1$ and $D_0\ge B_L+1$. For each crossing type, all its binary translates are still edges in the corresponding two-grid restriction and remain protected by the same inequalities. The two unrestricted crossing counts are therefore fully attained.

For $q=\lfloor N/3\rfloor$, the adjacent counts $(C_m(q),C_m(q+1))$ have sum $F_{m+2}$. Indeed, the binary digits of $q$ alternate starting with zero. Splitting by the low bit of the counted indices gives $C_m(2j)=C_{m-1}(j)$ and $C_m(2j+1)=C_{m-1}(j)+C_{m-1}(j+1)$. Appending a zero or one to the shift takes an adjacent pair of counts $(b,c)$ to $(b,b+c)$ or $(b+c,c)$, respectively. Starting at $(1,1)$ for one bit, alternating these steps gives consecutive Fibonacci numbers. Finally, $p=N/2+\lfloor (N/2)/3\rfloor$, so dropping the leading bit from the two differences for $A,B$ gives exactly the analogous adjacent sum $F_{m+1}$ on $m-1$ bits. The two contributions sum to $F_{m+3}$.

## Both extra weights in the upper half of the binary span

Assume $N/2\le t<u<L$. Write $t=p+f$, $u=k+r$ with integer parts $p,k$, distinct nonzero fractional parts $f,r$, and $a=k-p$. The two fractional parts may be assumed distinct because any strict order persists under a sufficiently small perturbation. The first point of $D$ is above $L+1$, and an $A,D$ crossing is blocked by the next point of $B$ following $A_L$. No old binary pair survives, since even the $B,C$ restriction has shift $u-t<N/2$.

Write $Q(d;\ell,h)$ for the number of $x$ with $0\le x\le L-d$, $\ell\le x\le h$, and $`x\mathbin{\&}(x+d)=0`$. Any candidate between two distinct grids has binary indices $x+d,x$ in grid offset order. For an $A,B$ or $A,C$ pair, checking its common extra translate is equivalent by complementation to checking the original grid pair at smaller index $x'=L-d-x$. Neither check can be obstructed by $D$. For a $B,C$ pair, the complement interchanges the grids, so it suffices to test for an $A$ obstruction at $x$ and $x'$.

The score splits as follows. Each column counts one unordered choice of disjoint extra subsets.

| Fractions | $A,B$ | $A,C$ | $B,C$ |
| --- | --- | --- | --- |
| $f<r$ | $C_m(p)+Q(p+1;L-p-a,a-1)$ | $C_m(k+1)$ | $C_m(a)+Q(a+1;L-k,k-a-1)$ |
| $r<f$ | $C_m(p+1)+Q(p;L-p-a+1,a-1)$ | $C_m(k)$ | $C_m(a)+Q(a-1;L-k+1,k-a)$ |

For the first row, $B$ precedes $C$ in each common bin. For an $A,B$ pair the within-bin edge always survives. The between-bin edge survives only before $C$ starts, so both $x$ and $x'$ must be below $a$. For an $A,C$ pair, $B$ blocks the within-bin edge. For a $B,C$ pair the within-bin edge survives, and the between-bin edge needs the bin after the smaller endpoint to lie above the final bin of $A$, giving $x,x'\ge L-k$. For the second row, $C$ precedes $B$ in each common bin. For an $A,B$ pair the between-bin edge survives, and the within-bin edge again needs $x,x'<a$. For an $A,C$ pair, $B$ blocks the between-bin edge. For a $B,C$ pair the within-bin edge survives, and the between-bin edge needs the bin of the larger endpoint to lie above the final bin of $A$, giving $x,x'\ge L-k+1$. In both rows the grid criterion ensures these tests cover all common translates.

**If $t\ge 3N/4$, the score is at most $F_{m+3}$.** The two candidate index differences in the $A,B$ column have both leading bits set. Dropping them leaves two consecutive disjoint shift counts on $m-2$ bits, with sum at most $F_m$. The $A,C$ column has only one shift, also with both leading bits set, giving at most $F_{m-1}$. The $B,C$ column is at most the two-grid bound $F_{m+2}$, and the sum is $F_{m+3}$. The same bound holds for $p=k$ in the upper half. The first row then has $a=0$, the clipped $A,B$ term vanishes, and the total is at most $F_{m+1}+1+m\le F_{m+3}$.

The upper-half bound also holds for $k=L-1$. The $A,C$ column then consists of one pair whose $C$ index is zero. If $f<r$, the $A$ endpoint is $A_L$, which blocks the crossing from $C_0$ to the next $B$ point in the $B,C$ restriction. If $r<f$, the $A$ endpoint is $A_{L-1}$, which blocks the crossing from the previous $B$ point to $C_0$. In both cases the blocked crossing has disjoint indices since one index is zero. The $A,C$ contribution therefore fits within the $B,C$ upper bound of $F_{m+2}$. The $A,B$ bound is $F_{m+1}$ by dropping the leading bit in its two candidate differences.

## Fractional orders

For two extra weights, again write $t=p+f$ and $u=k+r$ with integer parts $p,k$ and fractional parts $f,r$. The four residues are distinct, so $f,r>0$, $f\ne r$ and $f+r\ne1$. The cyclic order of the residues of $A,B,C,D$ gives the following three index shifts:

```math
(k-p, p+k+1, b),\qquad
b=\begin{cases}
p & f\lt r,\quad f+r<1,
\\ k & r\lt f,\quad f+r<1,
\\ k+1 & f\lt r,\quad f+r>1,
\\ p+1 & r\lt f,\quad f+r>1.
\end{cases}
```

In all four orders the $B,C$ edge is within a bin, and $A,D$ crosses a bin boundary if $f+r<1$ and is within a bin otherwise. Their integer differences are $k-p$ and $p+k+1$. The remaining two edges are common translates of one pair. They use $A,B$ with integer difference $p$ for cyclic order $A,B,C,D$, $A,C$ with difference $k$ for $A,C,B,D$, $A,C$ with difference $k+1$ for $A,D,B,C$, and $A,B$ with difference $p+1$ for $A,D,C,B$. The index shifts determine the cyclic candidate counts below.

## Exact formula below the binary span

Suppose $0<t<u$ and $t+u<L=2^m-1$. Use the notation $p,k,f,r$ and $b$ from the preceding section and set $a=k-p$. All extra offsets have distinct residues under the strict-order assumption. The three pairs identified by the cyclic residue test have no blocker at any integer index, so they contribute exactly $C_m(a)+C_m(p+k+1)+C_m(b)$ in the finite grids. An old binary pair cannot survive even the $A,B$ restriction, because $t<N/2$.

For a noncyclic candidate, write its endpoint indices as $x+d,x$ in increasing extra-offset order. A potential blocker with index $x+z$ obstructs precisely $-z\le x\le L-z$. There must be at least one blocker in the infinite grids in one of the required common extra translates. Complementing in the full ground set sends that translate to the complementary extra translate and replaces $x$ by $L-d-x$. A blocker at integer offset $z$ is thereby paired with one at offset $d-z$. If any blocker has $0\le z\le d$, it obstructs the whole feasible interval $0\le x\le L-d$. Otherwise a negative blocker $z$ imposes $x\le -z-1$ and its reflected blocker imposes $L-d-x\le -z-1$. Thus only the greatest negative blocker offset matters.

Write $B_m(d,v)=Q(d;L-d-v,v)$ for the resulting count for the bound $v=-z-1$. The following are the only noncyclic candidates left after the full-interval blockers are removed. Each table entry is $(d,v)$.

| Fractional conditions | $A,B$ | $A,C$ | $B,C$ |
| --- | --- | --- | --- |
| $f<r,\ f+r<1$ | $(p+1,a-1)$ | $(k+1,p-1)$ | $(a+1,p-1)$ |
| $r<f,\ f+r<1$ | $(p,a-1)$ and $(p+1,k-1)$ | | $(a-1,p)$ |
| $f<r,\ f+r>1$ | $(p,k)$ and $(p+1,a-1)$ | | $(a+1,p-1)$ |
| $r<f,\ f+r>1$ | $(p,a-1)$ | $(k,p)$ | $(a-1,p)$ |

To obtain the entries, for offsets $h_0<h_1$ use $d=\lfloor h_1-h_0\rfloor$ and $\lceil h_1-h_0\rceil$, and test whether a grid offset $h$ has an integer $z$ in the open interval with endpoints $h_0+d+w-h$ and $h_1+w-h$. Here $w=0,u$ for $A,B$, $w=0,t$ for $A,C$, and $w=0$ for $A,D$ or $B,C$. For example, in the first row at $A,B$ with $d=p+1$ and $w=0$, the potential blockers in $C$ and $D$ have $z=p-k$ and $z=-k$. Their reflections account for the $w=u$ blockers. When $a>0$, the stronger bound is $v=a-1$. When $a=0$, the same expression gives an empty interval, reflecting the full-interval blocker at zero. For the noncyclic $A,D$ candidate, the $B,C$ blockers lie in $[0,d]$ in all four rows. The exact score is the three cyclic counts plus $B_m(d,v)$ for each entry in the applicable row.

**If $p+2k<L$, the Fibonacci bound holds in every dimension.** In every boundary entry $d+2v\le p+2k$, since $p\le k$. But a nonempty interval $L-d-v\le x\le v$ requires $d+2v\ge L$. Only the three cyclic counts contribute. The arguments $a$ and $p+k+1$ have opposite parity. All three $C_m$ counts are at most $F_{m+1}$, and the even argument has the better bound $F_m$ by $C_m(2d)=C_{m-1}(d)$. Thus the sum is at most $2F_{m+1}+F_m=F_{m+3}$. The condition includes $t+2u<2^m-1$ and, for strict orders, the entire region $t+u<2^{m-1}$ because $p+2k\le2(p+k)$.

The same table and cyclic counts are exact throughout $0<t<u<L$, even when $t+u>L$. An old binary pair is blocked by the $A,B$ restriction if $t<N/2$, or by the $B,C$ restriction if $t\ge N/2$, since then $u-t<N/2$. The $A,B$, $A,C$ and $B,C$ restrictions still involve overlapping grids, and the blocker tests for those columns never used $t+u<L$. If the $A,D$ grids are separated, their only possible adjacency is $A_L,D_0$. For $t+u<N$, this adjacency has gap less than one and is already covered by the same test of $d=L$. For $t+u\ge N$, the first $B$ point above $A_L$ intervenes, since $t<L$ and the points are spaced by one. In that case $C_m(p+k+1)=0$, with the convention $C_m(d)=0$ for $d\ge N$. If $t+u$ is an integer above $L$, perturb within the strict order to use distinct residues. The table covers the perturbed order.

This extension makes the complete two-extra search finite on a square of integer parts. The proved cases cover $t<1$ and $u>L$, while $u=L$ gives a tie. For each remaining $1\le p\le k<L$, exactly the four fractional cases in the table need testing, omitting $r<f$ when $p=k$. Their scaled representatives $(f,r)=(1,2),(2,1),(3,6),(6,3)$ at scale eight preserve the floors of $t$, $u$, $t+u$ and $u-t$. Those floors fix all comparisons as long as the four values avoid integer ties to binary differences. The exterior construction above provides the value $F_{m+3}$ used as the initial lower bound in the search.

In the first and fourth fractional cases the vanishing-boundary test sharpens to $\max(2k-p-1,k+2p-1)<L$ and $\max(2k-p-2,k+2p)<L$, respectively. The right side in each maximum also bounds $d+2v=k+p-1$ for the $B,C$ boundary. When $t+u<L$, that $B,C$ term is always zero in every fractional case.

A direct induction that budgets $F_{m+2}$ for pairs omitting the lowest binary weight and $F_{m+1}$ for pairs using it fails in the overlap region. For the four binary weights scaled to $(8,16,32,64)$ and extras $(43,70)$, direct orbit counting gives twelve flippable pairs. Eleven use the lowest binary weight, exceeding the proposed allowance $F_5=5$. An induction needs to retain the tradeoff between the two counts.

The clipped terms nevertheless have a nonnegative binary recurrence. For $y=L-d-x$, disjointness of $x$ and $x+d$ is equivalent to $x$ being a submask of $y$. In particular $x\le y$, so $B_m(d,v)$ counts $x+y=L-d$ with $x$ a submask of $y$ and $y\le v$. In a bit position the two bits contribute a digit zero, one or two. A digit one forces the bit of $y$ to be one and the bit of $x$ to be zero. Splitting by the lowest digit gives

```math
\begin{aligned}
B_m(2e,v)&=B_{m-1}\bigl(e,\lfloor(v-1)/2\rfloor\bigr),
\\ B_m(2e+1,v)&=B_{m-1}\bigl(e,\lfloor v/2\rfloor\bigr)
            +B_{m-1}\bigl(e+1,\lfloor(v-1)/2\rfloor\bigr).
\end{aligned}
```

The count is zero when $v<0$ or $d\ge 2^m$, and $B_0(0,v)=1$ for $v\ge0$. For even $d$ the target sum is odd, forcing the digit one. For odd $d$ the target sum is even, so choosing the digit zero or two yields the two terms. This recurrence keeps the original bound $v$ in the induction rather than estimating the pairs using the lowest bit separately.

## Bounds from leading binary digits

Fix $j$ leading bits and write $m=j+e$, $R=2^e$. For the clipped count $B_m(d,v)$ put $n=2^m-1-d$, $D=\lfloor d/R\rfloor$, and $V=\lfloor v/R\rfloor$. The high part of $n$ is $n_H=2^j-1-D$. Its low part $n_L$ is between zero and $R-1$. Split $x,y$ in the submask interpretation into high and low bits. The low sum is either $n_L$ or $n_L+R$, with respective high sums $n_H$ and $n_H-1$. The bound $y\le v$ implies $y_H\le V$. Dropping the restriction on the low part of $y$ gives

```math
B_m(d,v)\le A\,s(n_L+1)+B\,s(R-n_L-1),
\quad
A=B_j(D,V),\quad B=B_j(D+1,V).
```

Here the unrestricted low block counts for sums $n_L$ and $n_L+R$ are $s(n_L+1)$ and $s(R-n_L-1)$. For the second count, replace each hyperbinary digit $c$ by $2-c$, giving the target $2R-2-(n_L+R)$. If $n_L=R-1$, this target is negative and the count is $s(0)=0$.

For $0\le q\le R$, each of $s(q),s(R-q)$ is at most $F_{e+1}$. Their sum is $s(R+q)$, which is at most $F_{e+2}$. The identity follows by induction in $e$: at an even $q$, halve the index, and at an odd $q$, add the identities for the two adjacent half-indices using the Stern recurrence. Hence the clipped count is at most $\max(A,B)F_{e+1}+\min(A,B)F_e$. This also applies to ordinary counts by treating $C_m(d)$ as $B_m(d,2^m-1)$.

For each fractional case, fix prefixes $P=\lfloor p/R\rfloor$ and $K=\lfloor k/R\rfloor$. Each score term has at most three possible difference prefixes and one upper bound for its cutoff prefix. For example, $\lfloor(k-p)/R\rfloor$ is $K-P-1$ or $K-P$, $\lfloor(p+k+1)/R\rfloor$ is $P+K$ or $P+K+1$, and $\lfloor(p-1)/R\rfloor\le P$. For each term take the maximum of $\max(A,B)$ over its difference prefixes, and take the maximum of $A+B$ separately. Sum these maxima over the terms to get $U_0,U_1$. For $e\ge1$ the upper bound is $F_{e-1}U_0+F_e U_1$, and at $e=0$ it is $U_0$. Therefore the cell is certified for all suffix lengths as soon as $U_0\le F_{j+3}$ and $U_1\le F_{j+4}$.

The search uses this test to avoid enumerating suffixes in certified cells. At eight leading bits, it certifies 99,764 of the 101,420 fractional-case cells remaining after the coarse geometric exclusions. The other cells still receive exact finite counts. In 101,617 tests over various dimensions and prefix lengths, the computed upper bounds covered the exact counts.

The maxima can be tightened by keeping the carries from both suffixes together. Write $p=PR+x$, $k=KR+y$, with $0\le x,y<R$. Every shift or cutoff in the score table has its prefix determined by the floors of

```math
\frac{x+1}{R},\quad\frac{y+1}{R},\quad
\frac{x-1}{R},\quad\frac{y-1}{R},\quad
\frac{y-x}{R},\quad\frac{y-x-1}{R},\quad\frac{y-x+1}{R},\quad
\frac{x+y+1}{R}.
```

There are twenty possible joint profiles, obtained by enumerating $R=1,2,4,8,16$. To see why the list suffices, fix a proposed profile for $R\ge2$. It specifies endpoint or interior ranges for $x$ and $y$, a range for $y-x$ cut at $-2,-1,0,1$, and a range for $x+y$ cut at $R-1$. The exceptional upward carry of $(y-x+1)/R$ requires $(x,y)=(0,R-1)$, already specified by the endpoint ranges. For $R=2W$, the three lower and upper bounds for $y$ are affine expressions in $W,x$. Each has an even coefficient on $W$, a coefficient in $`\{-1,0,1\}`$ on $x$, and constant part between $-2$ and $1$. Requiring each lower bound to be at most each upper bound either gives an inequality in $W$ alone or, after integer rounding, an affine lower or upper bound on $x$ with integer slope and constant part of absolute value at most three. Include the original axis bounds for $x$, then compare every lower bound with every upper bound. Such comparisons have integer slope and constant part of absolute value at most six, so their truth is constant for $W\ge7$. All powers $R\ge16$ therefore have the same feasible profiles as $R=16$.

For each joint profile the checker sums the term bounds first. It then maximizes the two resulting coefficients over profiles. This leaves 1,490 of the 101,420 eight-bit cells unresolved, down from 1,656 when allowing independent carries. Unresolved cells can be bisected on both axes and certified again. The search refines them through twelve leading bits before counting the remaining suffixes.

**Retaining parity reduces the eight-bit frontier to twelve cells.** For $e\ge2$, also retain $x\bmod2$ and $y\bmod2$. The resulting 38 profiles are obtained from $R=4,8,16,32$. For completeness, with fixed parities write $x=2X+\epsilon$, $y=2Y+\eta$, and set $R=4W$. In the axis, sum and difference constraints, substituting these expressions and rounding divides the original coefficient on $R$ by two, so the coefficient on $W$ is even. The new constant parts are in $[-2,1]$: the old constants were in that same interval, and the substitutions subtract either one parity, the sum of the two parities, or their difference before division by two. The feasibility argument for the joint carry profiles therefore applies with the same cutoff $W\ge7$. Thus $R=32$ covers every power of two at least 32.

For an even shift $d$, both Stern arguments in the leading-digit bound are even. Halving these indices changes the applicable Fibonacci bounds from $F_{e+1},F_{e+2}$ to $F_e,F_{e+1}$. For the two coefficients $(u_0,u_1)=(\max(A,B),A+B)$ of a term, its bounds at suffix lengths two and three are therefore $(u_1,u_0+u_1)$ if $d$ is even, and $(u_0+u_1,u_0+2u_1)$ otherwise. Sum these across terms before maximizing over the parity profiles. Comparing the resulting sums with $F_{j+5}$ and $F_{j+6}$ certifies a cell for all $e\ge2$ by the Fibonacci recurrence.

At depth eight only the three prefix locations $(\lfloor 2^j/3\rfloor,\lfloor 2^{j+1}/3\rfloor)$, $(\lfloor 2^j/3\rfloor,2^j-1)$ and $(\lfloor 2^{j+1}/3\rfloor,2^j-1)$ remain, each in all four fractional cases.

## All-dimensions certificate

**Theorem.** For every $m\ge1$, among strict subset-sum orders defined by a binary block of $m$ weights and two other positive weights, the largest number of flippable pairs is $F_{m+3}$. This establishes the flippable-pair part of [Searles’ conjecture](https://arxiv.org/abs/1103.3938) on this family. The unrestricted flippable-pair bound and the facet-count assertion are separate.

The lower bound is the large-$`u`$ construction above, with the three-weight case checked directly. For the upper bound, the eight-bit certificate starts the induction. Each of the three exceptional prefix locations has four children obtained by appending one bit to each prefix. At every depth the three children at the same exceptional locations are retained. The nine other children satisfy the parity certificate for every suffix length of at least two. At depth $m-2$ we use the exact score formula for the three exceptional locations with each of the sixteen ways to fill their last two bits. The verifier also checks the dimensions $1\le m<10$, which precede this induction.

**Why one finite computation proves every refinement.** Fix the parity of the dimension index $j$, write $N=2^j$, and consider its progression by twos. Every index in the child and terminal checks has the form $\lfloor aN/3\rfloor+c$, with integer $a,c$. For example, the child prefix $2\lfloor (N/2)/3\rfloor+i$ is $(N-2r)/3+i$ for the fixed residue $r=(N/2)\bmod3$. Terminal cells use four times a prefix of length $j-2$, with the same calculation using four and $N/4$. Comparisons with zero and $N-1$ have constant sign on each progression, as checked from their affine coefficients. An invalid shift gives zero, and any cutoff above $N-1$ can be replaced by $N-1$.

The remaining clipped-count sequences have state $(a,c,b,h)$, denoting $B_j(\lfloor aN/3\rfloor+c,\lfloor bN/3\rfloor+h)$. The certificate uses $0\le a,b\le3$ and offsets between $-12$ and $12$, checks that every required term is represented, and checks that the states are closed under the two-bit recurrence. In fact, on the fixed parity

```math
\left\lfloor\frac{a(4N)}3\right\rfloor+c
=4\left\lfloor\frac{aN}3\right\rfloor+(aN\bmod3)+c.
```

Apply the two lowest-bit reductions to the constant terms. The high multiples of four remain unchanged after the reductions, so the resulting transition is a fixed nonnegative integer matrix $M$ on states. Invalid states that stay invalid have zero rows. If $v_0$ is the vector of exact clipped counts in the first dimension of the progression, the certificate verifies the integer identity

```math
(M^4-5M^3+8M^2-5M+I)v_0=0.
```

Multiplying by any $M^i$ proves the same recurrence at every later position. Its polynomial factors as $(E-1)^2(E^2-3E+1)$ for the step operator $E$. The Fibonacci target on either progression satisfies $E^2-3E+1=0$.

To prove each coefficient inequality, subtract a fixed choice of the term coefficients from the target to form a deficit sequence $g$. It satisfies the same annihilating polynomial. Thus the second differences $h_i=g_{i+2}-2g_{i+1}+g_i$ satisfy $h_{i+2}=3h_{i+1}-h_i$. The four checks $g_0\ge0$, $g_1-g_0\ge0$, $h_0\ge0$, and $h_1-h_0\ge0$ imply that every deficit is nonnegative. For a bound involving $\max(A,B)$, choose either $A$ or $B$ independently per term, keep that choice fixed on the progression, and apply the same four linear checks. The verifier sums the worst choice per term for each functional, which checks every choice at once. This covers the maximum without treating a maximum of sequences as a linear recurrence. The exact terminal scores use the same four checks without any maximum.

The executable certificate verifies 72 child cases and 320 terminal cases across the two dimension parities. This is a computer-assisted proof with a finite exact-integer certificate.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 verify_two_extra_bound.py
```
