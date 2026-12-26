# When the rounded bound is attained at large orders

Let $`V`$ have $`n`$ points. Fix $`1\le i\le n`$ and $`i+2\le r\le k=i+t`$. Put
$`p=r-i+1`$, $`d=t+1`$ and $`n-i+1=ad+b`$ with $`0\le b\lt d`$.
For an $`r`$-uniform family in which each $`i`$-set has at most $`t`$
other points in the union of its incident edges, the [rounded bound](rounded.md) is
```math
 M_r(n)=\frac{\binom n{i-1}}{\binom r{i-1}}
 \left(a\binom dp+\binom bp\right).
```

**Corollary.** For all sufficiently large $`n`$ depending only on $`i,k`$,
the maximum equals $`M_r(n)`$ if and only if, for every $`0\le j\lt i`$,
```math
 A_j=\frac{a\binom{n-j}{i-1-j}}{\binom{k-j}{i-1-j}}\in\mathbb Z,
 \qquad
 \text{and, if }b\ge p,\quad
 \frac{\binom{n-j}{i-1-j}}{\binom{i+b-1-j}{i-1-j}}\in\mathbb Z.
```
Necessity holds at every order. Only the first test applies for $`b=0`$
or at the packing endpoint $`r=k`$. If a test fails the bound is strict.
The exact maximum in that case is outside this corollary.

## Blocks and the leave

By [`rounded_iff`](StarRoundedEquality.lean), equality is equivalent to
the following [block structure](StarResidue.lean). The full blocks form a
packing of $`i`$-sets by $`k`$-sets, with exactly $`a`$ full blocks through
each $`(i-1)`$-set. Write $`L`$ for the leave, the $`i`$-sets they miss.
Each $`(i-1)`$-set lies in exactly $`b`$ members of $`L`$.

* If $`b\lt p`$, each member of $`L`$ is itself a block.
* If $`b\ge p`$, put $`\ell=i+b-1`$. The short blocks form a Steiner system
  $`S(i-1,\ell,n)`$, and $`L`$ consists of all their $`i`$-subsets. Indeed,
  through each $`(i-1)`$-set the remaining $`b`$ points fill exactly one
  short block.

The family consists of all $`r`$-subsets of the blocks. Counting
$`(i-1)`$-sets containing a fixed $`j`$-set inside the incident full and
short blocks gives the two tests. For $`i=1`$ partition into $`a`$
full blocks and use singletons for the remainder if $`b\lt p`$, or one
block of size $`b`$ otherwise.

## Completing a prescribed leave

Let $`i\ge2`$. [Keevash](https://arxiv.org/pdf/1401.3665v4#page=2)
proved the general design existence theorem. For both design existence
and dense decomposition we use Glock, Kühn, Lo and Osthus,
[*The existence of designs via iterative absorption*](https://doi.org/10.1090/memo/1406),
[Theorems 1.1 and 1.4](https://arxiv.org/pdf/1611.06827v3#page=3).
The application below is a written proof. The Lean block characterization
uses the index $`i-1`$ in place of $`i`$.

Count the $`i`$-sets through a fixed $`j`$-set $`J`$ by first extending
it to an $`(i-1)`$-set. Each is counted $`i-j`$ times. With
$`C_j=\binom{n-j}{i-1-j}`$ and $`G=\binom{V}{i}\setminus L`$ this gives
```math
 \deg_L(J)=\frac{b C_j}{i-j},\qquad
 \deg_G(J)=\frac{ad C_j}{i-j}=A_j\binom{k-j}{i-j}.
```
Thus the first test makes every required leave degree integral, by
subtracting the second expression from $`\binom{n-j}{i-j}`$.

When $`0\lt b\lt p`$, integrality of $`bC_j/(i-j)`$ for all $`j`$
is precisely the divisibility requirement for a simple $`(i-1)`$-design
of block size $`i`$ and index $`b`$.
When $`b\ge p`$, the second test gives the divisibilities for the short
Steiner system. Theorem 1.1 gives both constructions with distinct
blocks. The indices are bounded and any fixed number of
$`(i-2)`$-sets have $`n-O(1)`$ common extensions in the complete
$`(i-1)`$-graph, giving typicality with density one. For $`b=0`$ take
the empty leave.

Now **any** leave of the indicated kind works. The displayed identity
makes $`G`$ divisible by the complete $`i`$-graph on $`k`$ points.
This clique is weakly regular and $`G`$ has minimum $`(i-1)`$-degree
$`n-i+1-b=n-O(1)`$. Theorem 1.4 therefore decomposes $`G`$ into these
cliques for large $`n`$. At each $`(i-1)`$-set they partition the $`ad`$
remaining extensions into $`a`$ parts of size $`d`$. Finitely many
possible remainders allow a common threshold.

We can prescribe a partial packing of full blocks covering no member of
$`L`$, with at most $`\varepsilon n`$ blocks through each $`(i-1)`$-set.
Removing their $`i`$-subsets preserves divisibility and costs at most
$`d\varepsilon n`$ in minimum degree. Choose $`d\varepsilon`$ smaller
than the positive constant in Theorem 1.4 and apply it to the remainder.

For $`i=2`$ see [Chang, Dukes and Feng](https://arxiv.org/pdf/1905.12151v1#page=2)
for the prescribed-leave argument. When $`i=2`$ and $`b\ge p`$ the full
blocks form a [uniform group divisible design](https://arxiv.org/pdf/2510.05375v2#page=3)
with group size $`b+1`$.

## Every remainder occurs

Attainment is eventually periodic with period $`k!`$. Write
$`h=i-1-j`$ and $`(x)_h=x(x-1)\cdots(x-h+1)`$, with $`(x)_0=1`$.
The two quotients are
```math
 \frac{(n-i+1-b)(n-j)_h}{d(k-j)_h},\qquad
 \frac{(n-j)_h}{(i+b-1-j)_h}.
```
Both denominators divide $`k!`$, since $`d(k-j)_h=(k-j)!/(d-1)!`$
and the second denominator divides $`(i+b-1)!`$. Adding $`k!`$ also
preserves $`b`$, so both divisibility tests are unchanged.
In particular, for each $`0\le b\lt d`$, all sufficiently
large $`n\equiv i+b-1\pmod{k!}`$ attain the bound. Substituting
$`i+b-1`$ for $`n`$ gives zero in the first quotient and one in the second
when required. Taking $`r=i+2`$ yields blocks whose shadows work for
every $`r`$ up to $`k`$, since a short block of size below $`r`$
contributes no $`r`$-sets.

## Clique counts

The same tests apply to the maximum number of $`r`$-cliques in an
$`s`$-uniform host of maximum $`i`$-degree at most $`D`$, for
$`i\lt s\le r`$. Set $`m=r-i`$ and $`u=s-i`$. Either of the following
conditions suffices.

* $`s=i+1`$ and $`D=t`$.
* $`\binom tu\le D`$ and
  $`D+\binom{\max(0,2m-t-1)}u\lt 2\binom mu`$.

The clique family satisfies the support cap directly in the first case
and by [`cliques_short_of_room`](StarHostRank.lean) in the second.
Conversely, take all $`s`$-subsets of the blocks as host edges.
Each $`i`$-set lies in just one block, so its degree is at most
$`\binom tu`$. The host contains all the required cliques. It attains
$`M_{r'}(n)`$ simultaneously for every $`r\le r'\le k`$. Indeed,
every $`(i+1)`$-subset of an $`r'`$-clique lies in an $`r`$-clique, so
the support cap persists. Through each $`(i-1)`$-set the blocks supply
$`a\binom d{r'-i+1}+\binom b{r'-i+1}`$ distinct $`r'`$-cliques, since
no $`i`$-set occurs in two blocks.

For an instance of [Kirsch–Radcliffe Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19),
take $`i=2,k=12,r=10,s=4,D=45`$ and $`n=110q+10`$ for positive
integers $`q`$. Here $`D=\binom{10}2`$ and
$`45+\binom52=55\lt56=2\binom82`$.
We have $`a=10q`$ and $`b=9`$, so a Steiner system $`S(2,12,n)`$
is impossible. The short blocks have size ten. The tests reduce to
$`10\mid n`$ and $`12\mid an`$. Since $`an=100q(11q+1)`$, for all
large $`q\equiv0,1\pmod3`$ the exact maximum is
$`n(550q+1)/10`$. This integer bound is strict for every
$`q\equiv2\pmod3`$.
