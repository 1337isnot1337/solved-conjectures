# The fourth band of forbidden subset sums

Let $F(N,t)$ be the largest size of a subset of $[1,N]$ with no distinct subset sum equal to $t$. Write $q(t)$ for the least positive integer not dividing $t$.

**Theorem.** If $t/N\to x\in[4,5]$ as $N\to\infty$, then

```math
\begin{aligned}
\frac{F(N,t)}N=\max\bigg\{&1-\frac x5,\ \frac{x}{30},\ \frac1{q(t)},
\\ &\frac{2-x/6}{7}\ \text{if }7\nmid t,\quad
\frac{3-3x/10}{11}\ \text{if }11\nmid t,\quad
\frac{3-x/4}{13}\ \text{if }13\nmid t\bigg\}+o(1).
\end{aligned}
\tag{1}
```

Expressions with unmet conditions are omitted. The first two terms have maximum at least $1/7$. Thus for $N=\lfloor ct\rfloor$, $1/5\le c\le1/4$, running over residues of $t$ modulo $420\cdot11\cdot13$ and multiplying (1) at $x=1/c$ by $c$ gives **all** limit points of $F(N,t)/t$. Every residue recurs infinitely often. Together with [the fifth band](FIVE.md) and [ChanTinPing's reflection identity](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) this gives a finite description for $0<c\le1/4$ and $3/4\le c<1$ in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15).

At $c=7/30$ there are exactly **three** limits even if $q(t)=8$ is fixed.

| Divisibility condition | Limit relative to $t$ |
| --- | --- |
| $11\nmid t$ | $2/55$ |
| $11\mid t,\ 13\nmid t$ | $9/260$ |
| $11\mid t,\ 13\mid t$ | $1/30$ |

For example, take $t=420m$ with $m$ odd and impose the indicated conditions on $m$.

The first two lower bounds use $(t/5,t/4)$ and $(t/6,t/5)$ cut at $N$. The third uses multiples of $q(t)$. For an applicable prime $d=7,11,13$ put $u=-t\bmod d$. Take the multiples of $d$ and the elements of classes $iu$ above $it/(d-1)$, for $i=1$ at seven and $i=1,2$ otherwise. To reach the target residue the sum of these indices must be at least $d-1$, forcing a sum above $t$.

We give the upper bound below. The two finite checks are [four.py](four.py) and [four-windows.cpp](four-windows.cpp). The second uses exact integer enclosures of a family of inequalities. Its proof is in Section 5.

## 1. Setup

Assume an excess by a fixed positive fraction of $N$. The [transfer to a monoid](PROOF.md) supplies an additive monoid $S$ of nonnegative integers containing zero and missing $t$, still with such an excess. As in [the fifth band](FIVE.md), pass to subsequences to fix bounded data and take limits. Until Section 5 use the current cutoff as the unit of length and cardinality. Write $f(y)$ for the limiting count through $y$ in these units, zero for $y\le0$. This function is continuous by the unit Lipschitz bound. Write $\rho=f(1)$, $a$ for the limiting least positive member and $X$ for the target in the same units.

For $q(t)\le5$ the first paragraph of [Section 1 of the gap argument](GAPS.md) applies. There is no least nondivisor six. We have two cases.

- **I.** If $q(t)=7$, use cutoff $N$, $X=x$ and $1/Q=\max(1-x/5,(2-x/6)/7)$. Here $5\le Q\le6$.
- **II.** Otherwise $420\mid t$. Use cutoff $N_0=\lfloor 7t/30\rfloor$, $X=30/7$ and $Q=7$. The excess over $\max(N-t/5,t/30)$ persists at this crossing by monotonicity below $N_0$ and the unit bound on increments above $N_0$. We return to $N$ in Section 7.

In both cases $\rho>1/Q$. The gcd through the cutoff is one. Indeed it is below $Q$ by counting, hence divides $t$. If $g$ is the gcd of a positive-mass prefix through $y$ and $g\mid t$, then

```math
gf(y)\le\phi_X(y),\qquad
\phi_T(y)=\max_{j\ge1}\frac{2jy-T}{j(j+1)}
```

by [Section 2 of the range proof](RANGE.md). The maximum is at $j=\lceil T/y\rceil$. In particular $\phi_X(1)/2\le1/10$.

Here are reminders of the sumset rules we will use. For a bounded order $d\nmid t$, let $A$ be the support through the cutoff modulo $d$, including zero. It generates the group. For $m=|A|$, let $\alpha_i$ be the limiting minimum in class $i\in A$, with $\alpha_0=0$. Put $M=\sum_{i\in A}\alpha_i$, $z=\max\alpha_i$ and let $\lambda$ be $d$ times the normalized number of missing positive multiples through the cutoff. Class capacities imply

```math
M+\lambda\le m-d\rho\lt m-d/Q .
\tag{2}
```

The cost of a word is the sum of the minima of its letters. A word of cost below one produces a class in $A$ by closure. A word giving a class in $A$ costs at least its minimum. If $\lambda<1/2$, all multiples above $2\lambda$ with a positive limiting margin are present by the [dense multiples argument](RANGE.md). Hence a word for the target residue must cost at least $X-2\lambda$.

For prime $d$ and $m<d$ we have

```math
M\ge(m-1)/2,\qquad mz\le2M.
\tag{3}
```

Indeed order the minima as $0=u_0\le\cdots\le u_{m-1}=z$. The first $i+1$ and first $m-i$ classes have sumset size at least $m$, so $u_i+u_{m-1-i}\ge z$. Similarly $u_i+u_{m-i}\ge1$ for $1\le i<m$. Summing proves (3). We use Kneser's theorem in the form and with the period convention of [Section 3 of the range proof](RANGE.md).

For an actual member of $S$ tending to $b>0$ in the chosen units, put $D_b(y)=f(y)-f(y-b)$. By the Apéry count this is the normalized number of residues through $y$ modulo that member. A list of $J\ge2$ nonnegative thresholds $y_i$ of sum at most $X+b$ gives the inequality

```math
\sum_i D_b(y_i)\le b
\tag{4}
```

unless in some bounded order $d\nmid t$ the corresponding support sum is aperiodic and misses the target. In such a quotient we have

```math
\sum_i (|A_i|-1)+2\le d,\qquad
\sum_i D_b(y_i)\le b\left(1+\frac{J-2}d\right)
\tag{5}
```

for the projected supports $A_i$. Indeed make the sum of thresholds strictly less than the integer target plus the modulus by trimming a positive threshold by $o(N)$ if necessary. Each residue sum then misses the target by padding. Kneser with stabilizer index $d$ gives (5) at finite level up to rounding. In a strict violation of (4) the index stays bounded. Copies of a trimmed threshold may all be trimmed identically. When four full copies are needed, keep them intact and trim an extra positive threshold. Four full copies alone have spare budget.

### Large minimum

We show $a<1/2$. Suppose otherwise. Retain $b,D,g,v,\kappa,C,j$ of [Section 5 of the range proof](RANGE.md), where $g$ is now the difference gcd and $b$ is the maximum. As in [Section 2 of the gap argument](GAPS.md), $\kappa<v\le Q/(2g)$. For $g=1$,

```math
2\kappa a+C\le 2\kappa-\kappa(\kappa+1)/Q\lt X .
```

For I use $\kappa\le2$ and for II use $\kappa\le3$. For $g\ge2$ the bound $3Q/(4g)-1/2$ plus round-up cost $Q/4$ also suffices. Thus the multiple $j\ge2\kappa$ of $g$ chosen there exists, with

```math
jb-C\le X\le(j+g)a+C .
```

If $v<2$ then $j\ge4$ since $(X-C)/a>4$ by $C\le2(1-a)$ and $a<1$. For $g=3$ in II this ratio even exceeds six by $a\le4/7$. Thus (10) there applies, contradicting $\rho>\max(1-X/5,X/30)$.

For $v\ge2$ in I use the bound $L(v)$ of [the gap argument](GAPS.md). At $2$ it is at most $31/8<4$. At $Q/2$ it is $3Q/4-5/16<12-42/Q\le X$ by concavity of the difference and checking $Q=5,6$.

For $v\ge2$ in II we have $g=1$. For $\kappa=1$, using $C/D\le 2-2/v$ gives $X\le 3/v+23/7-2v/7\le59/14$, impossible. For $\kappa=3$ the lower bound $X\ge6b-C>6a+12/7$ suffices. For $\kappa=2$ we have $C<4D-6/7$ and $D>2/7$. At $j=4$ this gives $X<a+4-6/7$, impossible. For $j\ge6$ we get $X>6a+2D+6/7$, also impossible.

At $j=5$ we get $X<2a+4-6/7$, so $4/7<a<5/7$. Take $T=(X+a)/5<1$. Then $f(T)\ge\rho-(1-T)>a/5>(T-a)/4$. Since the prefix lies in $[a,T]$ apart from zero, in each bounded order $d\nmid t$ it occupies more than $d/4$ classes. Five copies therefore reach the target by (5) and $5\lfloor d/4\rfloor+2>d$ for $d\ge8$. But $T\le2a$, so (4) at $b=a$ gives $5f(T)\le a$, a contradiction.

## 2. Small supports

In II retain two possible exceptional types through $N_0$. Each has the form

```math
A=\{0,u,2u\},\qquad t\equiv-u\not\equiv0\pmod d,\qquad d=11\ \text{or}\ 13.
\tag{6}
```

Suppose first $m=2$. If $`A=\{0,u\}`$ then $u$ generates, $\alpha_u\ge1/2$, $\lambda<1/2$ and $d<3Q/2$. Writing $t=ju$ in the group, $1\le j<d$, we may exclude $j=1$ immediately since $X>1+2\lambda$. For $j\ge2$ this gives $X<j(2-d/Q)$ as in the [two-class argument](RANGE.md). In I the only orders are seven and eight. Seven would give $\rho\le(2-X/6)/7$ by that same argument. At eight $j=4$ suffices for a contradiction. In II only eight and nine are possible. At nine we have $j\le6$ and even $6(2-9/7)=30/7$ is insufficient.

For $m=3$ we have $M\ge1$ by adding the two nonzero letters, or by doubling each if they are opposite. In the latter case a subgroup of order three alone would contradict generation. By (2), $d<2Q$.

### Orders eight and nine

In either case the two nonzero letters include a unit. At nine $3A$ reaches either possible target by [the check `pairs`](four.py). At eight the only ways $3A$ can fail after scaling a unit to one are $1,5$ and $1,7$ with target four. Both letters double outside the support. If $\lambda<1/2$, four copies of the cheaper letter cost at most $2M$, with $2M+2\lambda<26/7<X$. This rules out the failure. At nine if $\lambda<1/2$ the three-term word gives an immediate contradiction.

We need two conclusions also when $\lambda\ge1/2$. Three letters still suffice at order eight in the sense that $3A$ must reach the target. At nine we exclude $m=3$ altogether. Write $l_i=1-\alpha_i$ and let $w_i$ be the mass occupied by class $i$ multiplied by $d$, for the two nonzero classes. Thus $H_i=l_i-w_i$ measures holes in the available interval. We have

```math
\sum_i l_i\le1,\qquad
\sum_i w_i\gt d/7-1+\lambda.
```

We use a single letter $i$ with $ji=t$ in the group for some $3\le j\le6$. If

```math
j(1-w_i)\lt X,\qquad j(2w_i-l_i)\gt\lambda,\qquad
\lfloor j/2\rfloor l_i\gt jH_i ,
\tag{7}
```

there is a contradiction. Indeed split the $j$ copies into two parts as evenly as possible. A part of size $h$ has at most $hH_i$ holes in its interval from $h\alpha_i$ to $h$ in these class units, by the integer sumset bound. Adding the two parts covers the interior from $j(1-w_i)$ to $j(1-H_i)$ with any fixed positive margin. The reflected intervals overlap by more than the total holes, using the last inequality of (7). Since the width exceeds $\lambda$, subtracting copies of the least positive multiple of $d$ in $S$, of limiting size at most $\lambda$, puts the target inside with room.

- At eight in a failure of $3A$ choose the larger $w_i>(\lambda+1/7)/2$. We have $l_i\le1/2$, $j=4$ and $2w_i-l_i>\lambda-5/14\ge\lambda/4$, giving (7).
- At nine choose the larger $r_i=2w_i-l_i>\lambda-3/14\ge2/7$. Here $\lambda\ge1/2$ is possible only in II, since in I (2) gives $\lambda<2-9/6$. We have $l_i\le2/3$ by doubling or tripling the letter. Indeed if both multiples remain in the support then the letter generates only the subgroup of order three and the other nonzero letter belongs to it as well. Now $w_i\ge r_i$, $3r_i>l_i$, and one of $j=3,4,5,6$ gives the target. These inequalities imply (7) with $X=30/7$.

### Prime orders with three classes

In I only eleven remains. In II only eleven and thirteen remain. We have $\lambda<1/2$. If $4A$ reaches the target use $4z+2\lambda\le8M/3+2\lambda<X$ by (2) and (3).

For I at eleven, $5A$ fills the group and $5z+2\lambda\le10M/3+2\lambda<35/9<4$. For II at thirteen the same five-term test works whenever $5A$ reaches the target, since $M+\lambda<8/7$. The remaining possibilities up to unit scaling are as follows, by [`supports`](four.py). The same check covers the larger supports needed below.

- At eleven, the opposite pair $1,-1$ has target five or six. The two directions use five and six terms. Both would need cost at least $X-2\lambda$, so $M\ge(1/5+1/6)(X-2\lambda)$, contrary to $M+\lambda<10/7$.
- At thirteen the opposite pair has target six or seven. The shorter direction costs at most $6(M-1/2)$, still below $X-2\lambda$.
- For $1,2$ the target is nine or ten at eleven, and eleven or twelve at thirteen. The lower of each pair uses one one and the rest twos at cost at most $3M$ or $11M/3$, respectively, by (3). This is below $X-2\lambda$. The other choices give (6).

### A deficient residue class

In II we will use the following observation at $(d,m)=(13,4),(17,5)$. No nonzero class can lie in at most half of its lifts to any fixed multiple of $d$. Indeed define $W_i$ as one minus $d$ times the occupied mass, with $W_0$ reset to zero. Then $W_i\ge\alpha_i$ on $A$ and $W_i=1$ outside. Also $W_{i+j}\le W_i+W_j$ by the integer sumset bound, since at most one class unit can fall above the cutoff. This remains true with the reset at zero. Write $U=\sum_{i\in A}W_i$. Thus $U+\lambda<m-d/7$ and $\max W_i$ on $A$ is at most $2U/m$ by the ordering proof of (3).

A deficient class $i$ would give $W_i\ge(1+\alpha_i)/2$. If $\lambda\ge1/2$, then $U-M<1/7$ at thirteen and $U-M<1/14$ at seventeen. Hence $W_i>6/7$ or $W_i>13/14$, respectively, contradicting $W_i\le2U/m$. If $\lambda<1/2$, four terms reach the target by Kneser. Using $U\ge M+(1-z)/2$ gives

```math
X\le4z+2\lambda
\lt 2(m-d/7)-(m-4)z-(1-z)\le30/7 ,
```

also impossible.

## 3. Four summands

Set aside (6). We prove that $4A$ reaches the target in **every** bounded order. Otherwise reduce by the period of $4A$, retaining the notation $d,A$. Apply the [paired-prefix argument](RANGE.md) with four summands. For clarity, there are two supports $B,C$ through complementary positions with $|B|+|C|>2d/Q$ by integration, and $B+C\subseteq A$. Write $h$ for the size of the period of $4(B+C)$ and $D=d/h$. With bars denoting projection to order $D$, put $s=|\bar B|+|\bar C|-2$. Then

```math
4s+2\le D\lt(s+2)Q/2,\qquad D\nmid t,\qquad s\ge1 .
```

In I we have $s\le3$ and in II $s\le9$. In both, $2D/Q\ge s+1$. Thus the two supports together miss fewer than $h$ elements in their occupied cosets. Each pair of opposite-side cosets adds onto a full coset. Hence $A$ contains at least $s+1$ full cosets by Kneser in order $D$.

If there is any further point, then aperiodicity of $4A$ implies $d\ge4(s+1)h+2$. This is impossible in I. In II it requires $(s,D)=(1,9),(2,13),(3,17)$. The sum $\bar B+\bar C+3\bar A$ still misses the target, since $B+C$ consists of full cosets. It is aperiodic since all proper divisors of $D$ divide $t$. Thus $s+3(|\bar A|-1)+2\le D$, giving $|\bar A|=s+2$. At nine Section 2 already excludes this. Otherwise if the additional coset contains $r$ points, $4((s+1)h+r-1)+2\le Dh$ gives $r\le(h+2)/4\le h/2$ as $h\ge2$. The deficient-class observation applies, a contradiction.

Consequently $A$ consists of just $s+1$ full cosets and $h=1$ by aperiodicity. We may assume $m=s+1\ge4$. In I only $m=4,d=14$ could occur and [`pairs`](four.py) excludes it. For II, `failure_sets` enumerates generating supports up to multiplication by a unit, retaining aperiodic $4A$ and each missing nonzero target divisible by $\gcd(d,420)$. The pruning $2|2A|\le d$ is necessary by pigeonholing and applies to every partial support. Including the smaller cases from Section 2 there are 52 pairs of support and target up to the specified normalization.

- For $s=3$ only seventeen occurs. Here $M+\lambda<11/7$, $M\ge3/2$ and $z\le M/2$ by (3). Thus $5z+2\lambda<X$. If five copies miss, the letters $1,2,3$ can miss sixteen, and $1,2,-1$ can miss eleven. For the former use five threes and a one at cost at most $3M-1/2$ since $\alpha_2\ge1/2$. For the latter use six negative ones at cost at most $6(M-1)$ since $\alpha_1+\alpha_2\ge1$. Both give a contradiction.
- For $s\ge4$ there is one exceptional support at order 27, consisting of zero and the lifts of one and two modulo nine. The target is nine or eighteen. Pair a one with a two to get $M\ge3$ and note each one costs at least $1/3$ by tripling. Thus $\lambda<1/7$ by (2). Write $M_2$ for the sum of minima of the three classes above two. A uniformly chosen one and four twos, with lifts uniform subject to giving the target, have uniform individual marginals. Their average cost is $M/3+M_2\le4M/3-1$, below $X-2\lambda$ since $M+\lambda<22/7$.
- In all other cases $4\le s\le7$, $d=4s+3$ and the support after orientation is $[-b,p]$ modulo $d$, with $p+b=s$, $p\ge1$ and target $4p+i$ for $i=1$, or $i=2$ when $p=s$. Pair the positive letters to sum to $p+1$, and negative letters to $-b-1$. Hence $M\ge s/2$ and the positive minima sum to at most

```math
U=p/2+\delta-\lambda,\qquad \delta=(8-s)/14,\qquad 0\le\lambda\lt\delta.
```

Pairing indices from zero to $p$ with sum $p$ gives $\alpha_p\le2U/(p+1)$, and $\alpha_1\ge1/(p+1)$ by repeating one. Take three copies of $p$ and a pair of positives summing to $p+i$. Averaging over the pair gives cost at most

```math
\frac{6U}{p+1}+\frac{2(U-(i-1)/(p+1))}{p+1-i}.
```

The actual cost bound is strict by (2). The displayed bound plus $2\lambda$ is at most $X$ by the endpoint check at $0,\delta$ in [`progression`](four.py). This completes fourfold coverage.

## 4. Case I and the small orders in II

In I take the last member $b$ through half the cutoff. By multiples $1/4\le b\le1/2$. Put $y=1-b$ and $w=f(y)$. Now (4) applies with four full copies, so $w>1/Q-b/4$. If the gcd $g$ through $y$ does not divide $t$, then

```math
7\le g\lt\frac{y}{1/Q-b/4}\le\frac{4Q}{8-Q}\le12,\qquad
y-gw\lt b(Q/4-1)\le1/4 .
```

Thus all larger multiples are present. Three copies of the full support cannot give the target modulo $g$, since the remaining multiple would have size at least one. Reduce by the period of the threefold sum. Its order $d$ is $7,8,9$ or $11$, so $d=g$ and $\lambda<1/4$. Kneser gives $3(m-1)+2\le d$. The cases with $m\le3$ have been excluded by Section 2, including threefold coverage at eight and nine. For $m=4$ we must have eleven. By fourfold coverage and (3),

```math
X\le4z+2\lambda\le2(M+\lambda)\lt8-22/Q\le X ,
```

using $1/Q\ge(2-X/6)/7$. This proves $w\le\phi_X(y)$.

The rest of [Sections 4 and 5 of the gap argument](GAPS.md) now applies with $k=4$, $q=7$, $r=1/Q$. Indeed (4) there follows from fourfold coverage, as does the required inequality with a fifth, shorter threshold. A nondividing gcd through $b$ is at least seven. The function `cover` uses the same convex bounds with the two ranges separated at $150/37$, where the lines defining $r$ meet. It succeeds on three terminal rectangles. This finishes I.

In II we continue to suppose that (6) does not occur. For $8\le d<32$ when $A$ omits the target residue we claim

```math
|A|-1\ge\lfloor 2d/7\rfloor,
\qquad |A|-1\ge3\ \text{at nine}.
\tag{8}
```

Through order fifteen this was proved above. For the rest put $m=\lfloor 2d/7\rfloor$ and suppose $|A|\le m$. Any nontrivial period of $A$ or of a sum lying in $A$ and containing zero has order $h$ with $d/h\nmid t$, as the period subgroup lies in $A$ and the target residue cannot lie there. Thus $d/h$ is eight, nine, eleven or thirteen, and in each case Section 2 excludes a projection with at most $\lfloor m/h\rfloor$ classes. In particular $A$ is aperiodic.

Whenever two subsets of $A$ containing zero have total size at least $m+1$ and their sum lies in $A$, Kneser gives at least $h\lfloor m/h\rfloor$ points in the sum for period size $h$. This is $m$ except possibly for

```math
(d,h)=(18,2),(27,3),(26,2).
```

In each exception it is $m-1$. The sum consists of full cosets and there can be at most one further point. This gives at most three classes modulo nine in the first two cases. At twenty-six it gives at most four modulo thirteen, with the fourth class having just half of its possible lifts. Section 2 rules all these out.

Hence every such sum equals $A$, and there is at least one by the paired prefixes used in Section 3. Therefore $|A|=m$, and (3) holds by the same ordering argument since the sums contained in $A$ are aperiodic. Thus $\lambda<(m+1)/2-d/7\le1/2$. Fourfold coverage now gives the contradiction

```math
X\le4z+2\lambda\lt8(m-d/7-\lambda)/m+2\lambda\le X.
```

The function [`small_orders`](four.py) checks the divisor list and the last affine inequality at both endpoints.

For $d\ge32$, **when $A$ is an aperiodic summand of a sum missing the target**, the same paired prefixes give

```math
|A|-1\ge\min(\lfloor 2d/7\rfloor-1,\lceil2d/9\rceil)\ge2d/9 .
\tag{9}
```

Indeed if their sum $P$ is aperiodic it has at least $\lfloor2d/7\rfloor$ points. Otherwise the period index $D$ does not divide $t$ and $|P|\ge(d/D)\lfloor2D/7\rfloor$ by Kneser. Since $A$ is aperiodic it strictly contains $P$. Use $\lfloor2D/7\rfloor/D\ge2/9$ for $D\ge8$ not dividing 420.

## 5. Excluding a small least element in II

**Change units for Sections 5 and 6.** Divide positions and counts by $t/30$. Now the target is 30, the cutoff is 7 in the limit, $\rho=f(7)>1$ and $a<7/2$. Use $b$ for a positive limiting point of the monoid through this cutoff, represented along a subsequence by actual members. Take a Hausdorff limit of the normalized sets if necessary. Positive multiples of a point strictly below the cutoff are points whenever the multiples stay strictly below it.

For $0<y\le7$ we have

```math
f(y)\le U(y)=\max(\phi_{30}(y),V(y)),\qquad
V(y)=\max(\phi_9(y)/8,\phi_2(y)/11).
\tag{10}
```

For a nondividing prefix gcd $g$ we have $g\ge8$. At eight or nine the full support reaches the target residue with three copies by Section 2 and Kneser. Indeed, failing this, reduction gives $3(m-1)+2\le d\le9$, with $d=8$ or $9$. Subtract three representatives in the full support from the target and apply the prefix estimate with the remaining target at least nine. For $g\ge11$ use four representatives by Section 3, leaving at least two. This proves (10). In particular if $f(y)>V(y)$ the prefix gcd divides $t$.

### The inequalities checked

Take $b$ in a closed interval $[b_0,b_1]$ with $0<b_0<b_1\le2$. We know $a\ge a_0\ge0$. Put

```math
n=\left\lceil\frac{7-a_0}{b_0}\right\rceil,\qquad
y_i=7-ib_0,\quad z_i=\max(0,7-ib),\quad
R_i=D_b(z_i)\qquad(0\le i\lt n).
```

Then $R_0\ge\cdots\ge R_{n-1}\ge0$ by nesting. They sum to $\rho>1$ by telescoping, since $7-nb\le a_0$ and there is no atom at a point. Moreover $R_i\le b_1/4$ by fourfold coverage and (4).

A row is a vector of nonnegative integers $c_i$ with $4\le J=\sum c_i\le8$ and $\sum c_i y_i\le30+b_0$. The checker takes only some such rows. For a row we may use

```math
\sum_i c_iR_i\le b_1,
\tag{11}
```

unless (5) gives an obstruction in some bounded order $d\nmid t$. Use $c_i$ copies through $z_i$, with repeated zero thresholds interpreted as the singleton zero. With four full copies there is no obstruction. Otherwise write $C_i$ for the projected prefix, and $p_i=|C_i|-1$. For every active index ($c_i>0$), $C_i$ is aperiodic and omits the target. Thus (8) and (9) apply to $p_0$ when active. An obstruction requires

```math
\sum_i c_i p_i+2\le d .
\tag{12}
```

For any lower bound $`d_*`$ on the obstructing orders, the right side of (11) may be enlarged to $`b_1(1+(J-2)/d_*)`$ by (5).

Here is how we bound the $p_i$ in (12). Let $L_i$ and $H_i$ be the current lower and upper bounds on $R_i$. A positive lower bound is strict throughout, while zero is inclusive. Put

```math
m_i=\max\left(\sum_{j\ge i}L_j,\ 1-\sum_{j\lt i}H_j\right).
```

Then $f(z_i)>m_i$ when $m_i>0$. Start with the allowed part of $[a_0,7]$. If $[g,7/5]$ has already been excluded, remove also $[g/j,7/(5j)]$ for $1\le j\le6$ by taking multiples. Let $s_i$ be the remaining length up to $y_i$ and $w_i$ the lesser of $b_1$ and the remaining length in $[7-(i+1)b_1,y_i]$. The window may start below zero. Thus

```math
f(z_i)\le\min(s_i,U(y_i)),\qquad R_i\le w_i.
```

At any $0<v<y_i$ one can also use $U(v)$ plus the remaining length above $v$ through $y_i$ for the first bound. Since one residue class contributes at most $1/d$ times each of these lengths, we have

```math
p_i\ge\max\big(\lfloor dL_i/w_i\rfloor,\lfloor d m_i/s_i\rfloor\big).
\tag{13}
```

A zero length forces zero mass and the corresponding ratio is taken as zero. This argument uses only finitely many intervals, so endpoint rounding and the trims in (4) do not matter. If $m_i>0$ and $m_i\ge V(y_i)$ then $p_i\ge1$, since the prefix gcd divides $t$.

A further capacity test is useful at small orders. Suppose $m_i>0$, $p_i=p$ and there is no $h$ satisfying

```math
3\le h\le p,\quad h\mid d,\quad d/h\nmid420,\quad
h\left\lfloor\frac{p+2}h\right\rfloor\le p .
\tag{14}
```

Then the sum of the $p$ nonzero minima through $z_i$ is at least $p z_i/2$. Otherwise two complementary minima in the pairing for (3) have sum strictly below $z_i$. This yields two initial subsets containing zero, of total size $p+3$, whose sum lies in $C_i$. Aperiodicity of the sum would force size at least $p+2$. A nontrivial period of order $h$ forces size at least $h\lfloor(p+2)/h\rfloor$ by Kneser. This size is at most $p$ since $C_i$ is aperiodic. Hence $h\ge3$ and $d/h$ does not divide $t$ since the period lies in $C_i$. This would give (14). The bound is automatic at $p=0$.

The holes for multiples through $z_i$ in units of $d$ are at least $a_0$, and at least $\min(1,z_i/2)$. Otherwise dense multiples and four full representatives for the target residue would reach 30 since the remaining multiple has size at least two. Counting capacities and using monotonicity in $z_i$ gives

```math
2dm_i\lt (2+p)y_i-\max(2a_0,\min(2,y_i)).
\tag{15}
```

For $8\le d<80$, $d\nmid420$, [`support`](four-windows.cpp) starts with (8), (9), (13) and the gcd bound as applicable. It increases a proposed $p$ whenever (14) is impossible and (15) fails. Stopping at the first potential value suffices. For all $d\ge8$ the ratios in (13), with the additional lower bound $2/9$ on the ratio at index zero, give numbers $r_i$ with $p_i\ge d r_i-1$. Consequently if

```math
D\left(\sum c_i r_i-1\right)>J-2
```

then no $d\ge D$ works. The function `obstruction` scans the orders in increasing order and uses this last test to stop early, or at 80. If the tail is still possible at 80 it allows the error term for order 80.

### From the inequalities to the exclusion

The scale for all interval endpoints is $`5\,040\,000`$. Each upper bound rounds up, each lower bound rounds down or is weakened further. Deleted intervals round inward. The computations use only integers. The selected endpoints and layer counts are explicit in [the source](four-windows.cpp). Here is the logic of `exclude`.

1. Propagate nesting. Discard an empty box, one with $\sum H_i\le1$, or one contradicting a prefix bound. The upper bound on $f(z_i)$ minus $\sum_{j>i}L_j$ bounds $R_i$ above. Also $R_i>1-\sum_{j\ne i}H_j$.
2. For every selected row use the right side $B$ of (11), possibly enlarged as just proved. If $\sum c_iL_i\ge B$ discard the box. To upper-bound $R_i$ one can replace all $R_j$ in a consecutive block ending at $i$ by $R_i$ and all other variables by their lower bounds.
3. For $k=1,2$ we have $\sum(c_i-k)R_i<B-k$. Use the lower endpoints for positive coefficients and upper endpoints for negative coefficients. If this minimum is already too large, discard the box. Otherwise the slack divided by the absolute value of each nonzero coefficient bounds how far that variable can move from its minimizing endpoint.
4. After at most three such passes split a widest remaining interval at its integer midpoint. The midpoint belongs to the lower half. Both children must be excluded. Running out of precision, depth or node allowance without proving exclusion fails the certificate.

Here are the four calls to `cover`. The first two concern **any** point $b$. The last two use $b=a$.

| Range | Previously excluded points used | Intervals | Boxes visited |
| --- | --- | ---: | ---: |
| $[6/5,7/5]$ | none | 17 | 9,185 |
| $[14/15,6/5]$ | $[b_1,7/5]$ | 18 | 8,832 |
| $[7/10,14/15]$ | $[14/15,7/5]$ | 8 | 2,230 |
| $[7/5,2]$ | $[14/15,7/5]$ | 11 | 573 |

The first call takes $a_0=0$. In the second call the intervals are checked from right to left. Whenever $[g,H]$ is empty and $(j+1)g\le jH$, we have $a>H/j$. Indeed the intervals $[g/l,H/l]$ for integers $l\ge j$ cover $(0,H/j]$. A limiting minimum zero is also impossible by taking multiples of the actual minimum approaching an interior point. The second call uses this bound for $H=7/5$ and the first applicable $j$ from two to six. At its conclusion $a>7/10$. For the last two calls take $a_0=b_0$. This proves $a>2$.

## 6. The last two and three layers

Here we adapt the gap and weights in [ChanTinPing, supplement S3, parts 3 and 4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=9). The important extra point is to prove that the rows have **zero limiting error** even at bounded least nondivisor. We show this by concentration of shorter prefixes.

Put $w=f(7-a)$, $v=f(7-2a)$ and use (4) at $b=a$. We have $w>1-a/4$. For $2\le a\le5/2$ this exceeds or equals $(7-2a)/6$. Hence the prefix $Y$ through $7-a$ occupies more than $d/6$ classes in every bounded order $d\nmid t$, by its confinement to $[a,7-a]$ apart from zero. The row $(3,2)$ through $7,7-a$ is within budget and valid. Indeed in an aperiodic obstruction (8) and (9) give

```math
3(|A|-1)+2\lfloor d/6\rfloor+2>d ,
```

by [`small_orders`](four.py) below 32 and $2\lfloor d/6\rfloor+2>d/3$ thereafter. Thus $3(\rho-w)+2(w-v)\le a$. Since $\rho-w\ge w-v$ we obtain $v>1-2a/5$. This excludes $7/3\le a\le5/2$ where $v=0$.

For $2\le a<7/3$, let $Z$ be the prefix through $7-2a$. Its count $v$ exceeds $(7-3a)/5$, so it occupies more than $d/5$ classes in every such order. Seven copies reach the target. Indeed $7\lfloor d/5\rfloor+2>d$ for $d\ge8$ except nine, where any nonzero letter gives a multiple of three as required in at most six terms. A prefix through at least $2(7-2a)$ contains the twofold sum of $Z$ by closure.

For $5/2\le a<7/2$ instead use $(4,1)$ at $7,7-a$, valid by fourfold coverage and $35-a\le30+a$. Since $v=0$ we have

```math
4\rho\le a+3w,\qquad w>(4-a)/3\ge(7-2a)/4 .
\tag{16}
```

Thus $Y$ occupies more than $d/4$ classes in every such order and five copies reach the target.

In both ranges put $D=(30-5a)/4$. There is no point $b\in[D,5]$. Otherwise set $T=(30+b)/5\le7$. It is at least six, and $T-b\le a$. Five copies through $T$ contain the required seven copies of $Z$ or five of $Y$ respectively. The inclusions have room for the trims in (4), since $b>0$. This gives $5f(T)\le b$, whereas $f(T)\ge\rho-(7-T)>b/5$. Thus the threshold $7-a\in[D,5]$ may be reduced to $D$ without changing its support or residue count. We may use the original set of representatives there since even limiting points in the gap are excluded.

### Three layers

Write $r=\rho-w,\ s=w-v$. The residue counts at $7,D,7-2a$ are $r,s,v$. Each row $(i,j,k)$ used below has budget $7i+Dj+(7-2a)k\le30+a$ and supplies at least $2i+j+k\ge7$ copies of $Z$. In particular $ir+js+kv\le a$. The following positive combinations have total coefficient one on each of $r,s,v$. The sum of weights times the upper endpoint is at most one.

| Range | Combination |
| --- | --- |
| $[2,32/15]$ | $(6(1,2,5)+7(1,5,0)+17(3,1,2))/64$ |
| $[32/15,208/97]$ | $(2(0,6,1)+9(2,3,1)+7(3,0,4))/39$ |

This contradicts $\rho>1$. For $208/97\le a<7/3$, we have $a<30/13$ since otherwise $2a$ lies in the gap. Combining $(1,5,0)$ once and $(3,2,0)$ four times gives $r+s\le5a/13$.

A positive point $p\le7-2a$ has both $p+a$ and $2p$ outside the gap. Hence $p\in[a,D/2]\cup[5/2,D-a]$. If the latter interval is empty of points, [the repeated-sum endpoint bound, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) for thirteen summands gives $v\le30/13-a$, so $r+s+v\le1$ since $a\ge17/8$.

Otherwise let $h,H$ be the extreme points of the upper piece. The lower piece avoids $[D-H,5-h]$, since the gaps translated by $-h,-H$ overlap by $H-h\le D-a-5/2\le5-D$. Adding the available lengths gives

```math
v\le H-h+(D-H-a)+\max(0,D/2+h-5)\le D-a-5/2 .
```

Now $5a/13+D-a-5/2\le1$ by $a\ge208/97$, also impossible.

### Two layers

We have $5/2<a<10/3$ since $a$ itself cannot belong to the gap. Use thresholds $7,D$ for the residue counts $\rho-w,w$. Each row $(i,j)$ below has $i+j\ge5$, ensuring coverage by $Y$. The same endpoint test gives $\rho\le1$.

| Range | Combination |
| --- | --- |
| $[5/2,14/5]$ | $(3(2,4)+2(4,1))/14$ |
| $[14/5,23/8]$ | $(3(1,6)+5(4,1))/23$ |
| $[23/8,3]$ | $(3,3)/3$ |

For $34/11\le a<10/3$ the endpoint bound for nine summands on the positive part of $Y$ gives $w\le D-10/3$, contrary to (16).

For completeness take $3\le a\le34/11$. The positive part of $Y$ has span $L\le D-a\le3/4$ and mass $w>(4-a)/3\ge10/33$. Its difference gcd $g$ is one or two. Apply [Lev's interval theorem as in the range proof](RANGE.md) with $\kappa\le2$ for $g=1$, or $\kappa=1$ for $g=2$. Put $C=\kappa(2L-(\kappa+1)gw)$. The $j$-fold sum for $j\ge4$ contains every integer in the required class modulo $g$ strictly between $ja+C$ and $j(a+L)-C$ with a positive margin.

For $j=9$ the left endpoint is below 30 by the displayed bounds. The right endpoint is at least $9a+9gw>30$ by $L\ge\kappa gw$ and (16). This is impossible unless $g=2$ and the least element is odd. In this case seven terms cover the odd integers from 23 through 25 with room since $7a+C<23$ and $7a+14w>25$. Every point above five through seven must therefore come from an even integer, as $t$ is even. Divide these upper elements by two and use the endpoint bound at five summands with target 15. Their mass in the current units is at most $1/2$. The lower mass is at most $L/2\le3/8$, again impossible. This finishes the proof that (6) must occur in II.

## 7. Returning to the actual cutoff

Return to units of $N_0$. Write $X=30/7$ and $s=\lim N/N_0\in[6/7,15/14]$, so $x=X/s$. Let $\alpha,\beta$ be the minima in classes $u,2u$ in (6), and put $j=d-1$. Then

```math
\alpha+\beta+\lambda\lt3-d/7,\qquad
j\alpha+2\lambda\ge X,\qquad (j/2)\beta+2\lambda\ge X.
```

Here $\lambda<1/2$ by Section 2. These inequalities imply the following bounds.

| $d$ | $\lambda$ | $\alpha$ |
| --- | --- | --- |
| 11 | $<5/14$ | $<4/7-3\lambda/5$ |
| 13 | $<1/7$ | $<3/7-2\lambda/3$ |

Thus $2\lambda<s$ and the full deficit $\lambda$ for multiples persists at the actual cutoff. Any new class $vu$ with $3\le v\le j$ would give a word for the target with $\lfloor j/v\rfloor$ copies of this class and $j\bmod v$ ones. The cost plus $2\lambda$ is below $X$ by the table even at $s=15/14$, except for $d=13,v=3$. These affine comparisons are in [`restore`](four.py). In the exception a minimum $\gamma$ satisfies $4\gamma+2\lambda\ge X$, so that class contributes at most $\lambda/2$ in units of thirteen.

For $s\ge\beta$ the limiting count at the actual cutoff, divided by $N_0$ and multiplied by $d$, is thus at most

```math
3s-\alpha-\beta-\lambda+
\begin{cases}0&d=11,\\ \lambda/2&d=13\end{cases}
\ \le\ 3s-3X/j.
```

For $s<\beta$ use $2s-\alpha-\lambda\le 2s-X/j\le3s-3X/j$ since $s\ge6/7$. In this smaller-cutoff case no new class is possible as $\beta\le1$. Dividing by $ds$ now gives the applicable last term of (1). This contradicts the assumed excess and completes the proof.
