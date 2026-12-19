# The sharp dense-core obstruction with arbitrary shared padding

A second partial result on [Erdős problem 616](https://www.erdosproblems.com/616)
([issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019)).
Here we make an extra density assumption, but obtain the full classical
threshold under that assumption. The padding may be shared by arbitrarily
many edges. There is no condition on triple intersections inside the core.

**Theorem.** Let $`t\ge1`$ and
$`5t\lt r\le5t+\lfloor(t-1)/3\rfloor`$. Suppose an $`r`$-uniform
family has the property that every nonempty subfamily spanning at most
$`3r-3`$ points has a common point. Let $`M`$ be a set of $`n\le4t`$
points meeting every edge in at least $`k`$ points, where
```math
 b=\left\lfloor\frac{4t-n}{3}\right\rfloor,
 \qquad 4k-n+b\ge r+3 .
```
Then the family has a transversal of size at most $`t`$.

In particular the conclusion holds for $`n=3t+1+a`$, $`k=2t+1+h`$,
when $`0\le a\le3h`$ and $`n\le4t`$. Indeed
$`4k-n+b=\lfloor4(3k-n+t)/3\rfloor`$ and $`3k-n\ge3t+2`$.
This includes all $`3t+1`$-point cores meeting every edge in at least
$`2t+1`$ points. The [classical construction](MINIMUM-RANK-RIGIDITY.md)
on that core works at $`r=5t+1+\lfloor(t-1)/3\rfloor`$. Previously
the [shared-padding argument](../erdos-hajnal-tuza-local-transversal/DENSE-CORE-SHARED-PADDING-BARRIER.md)
for that core reached $`r\le5t+\lfloor t/8\rfloor`$.

## Proof

Suppose there is no such transversal. Any prescribed set of at most
$`t`$ points can be avoided by an edge. Hence $`n-k\ge t`$ (here $`k>0`$
by the numerical hypothesis). In particular $`0\le b\le t`$, and
```math
 3n\ge r+4t+3-b>9t-b,\qquad n\ge3t-b .
```
An omission of an edge is a subset of $`M`$ missed by that edge.
Call its part outside $`M`$ its padding.

**A repeated part forces a large triple intersection.** If three edges
have at most $`t`$ points in common, a fourth can avoid that intersection.
If two of the three share at least $`b`$ padding points, or one of them
uses at least $`k+b`$ core points, the four span at most
```math
 n+4(r-k)-b\le 3r-3,
```
which is impossible. Thus in either case the triple intersection has
at least $`t+1`$ points. The counting also works with repeated edges.

**Omissions meeting in exactly $`b`$ points.** Let $`C,D`$ have specified
$`t`$-point omissions $`T_C,T_D`$ with intersection $`W`$ of size $`b`$.
Choose an edge $`E`$ omitting $`W`$ and $`t-b`$ more points outside
$`T_C\cup T_D`$ in $`M`$, possible by the lower bound on $`n`$.
Then the three have at most
```math
 n-3t+2b\le t-b
```
common core points. Write $`j`$ for the number of common padding points.
If the total triple intersection has size at most $`t`$, choose a fourth
edge avoiding it and at least $`\max(0,b-j)`$ points of $`W`$. There is
room since the core part has size at most $`t-b`$ and $`W`$ is disjoint
from the intersection. The four span at most
```math
 n-\max(0,b-j)+4(r-k)-2j\le3r-3 .
```
Again this is impossible. Consequently $`j\ge b+1`$, so in particular
$`C,D`$ share at least $`b+1`$ padding points. This step uses the
[three-edge argument for larger cores](LARGER-CORE-PADDING.md) with
prescribed omissions. They need not be the entire missed sets.

**Passing to disjoint omissions.** Suppose $`A,C`$ have disjoint specified
omissions $`T_A,T_C`$ of sizes $`t-u,t`$, where $`0\le u\lt b`$.
Choose $`D`$ avoiding $`b`$ points of $`T_C`$ and $`t-b`$ points of
$`M\setminus(T_A\cup T_C)`$. Now $`C,D`$ share at least $`b`$ padding
points by the preceding step. Hence $`A,C,D`$ have at least $`t+1`$
points in common, of which at most
```math
 n-3t+u+b\le t-2b+u
```
are in the core. Thus already $`A,C`$ share at least $`2b-u+1`$
padding points.

**A triple contradicting the two conclusions.** Choose a minimum pair
$`A,B`$ with intersection size $`t+s`$. By the
[minimum-pair bound](NEAR-THRESHOLD-PETALS.md),
$`1\le s\le(r-5t+2)/3`$. Both edges meet $`M`$ in at least $`k`$
points, so
```math
 |A\cap B\cap M|\ge 2k-n\ge (r+3-n-b)/2\ge s.
```
For the last inequality use $`n+b\le4t`$ and $`r\le5t+(t-1)/3`$.
Take $`T_C`$ of size $`t`$ in $`A\cap M`$ containing at least $`s`$
points of $`B`$. This is possible since $`k\ge t`$ by the preceding
bounds on $`n,b,k`$. Choose $`C`$ avoiding $`T_C`$. The triple $`A,B,C`$
has at most $`t`$ common points.

Let $`u=\max(0,t-|M\setminus A|)`$. Then $`|A\cap M|\ge k+u`$
since $`n-k\ge t`$. Thus $`u\ge b`$ contradicts the first step.
Otherwise take $`T_A\subseteq M\setminus A`$ of size $`t-u`$.
These omissions are disjoint from $`T_C`$. The previous step forces
at least $`b`$ shared padding points for $`A,C`$, again contradicting
the first step.

The missing implication for the unrestricted problem is the existence
of such a core or a substitute giving the same span estimates.
