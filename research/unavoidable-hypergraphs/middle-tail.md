# The middle block and a prescribed last triple

This is a selection lemma for the [intermediate uniformities](middle.md). Let w be a nondecreasing supermodular function on a set V of N points, zero on the empty set. Write $`w(y\mid A)=w(A+y)-w(A)`$. The [one- and two-position facts](interval-select.md) will be used also after conditioning, which means passing to $`w(S\cup A)-w(S)`$ as a function of A.

## A distinguished candidate

On a set C of five points with total weight at most $`5/6`$, distinguish a point a. One can leave a triple Y with
```math
 w(y\mid C\setminus Y)\le1/3\qquad(y\in Y)
```
such that if a is in Y, then both remaining points in Y still have increments at most $`1/2`$ after a is fixed as well.

Suppose this fails. By the two-position fact there is a triple satisfying the displayed inequality. Thus it contains a, and some p in it has increment above $`1/2`$ after a is fixed. In particular $`w(C-p)\lt1/3`$.

* For every $`x\notin\{a,p\}`$ the triple left by fixing a and x must fail, and only p can cause this. Thus $`w(p\mid a,x)>1/3`$.
* Fixing a and p must also fail, giving some i with $`w(i\mid a,p)>1/3`$. Call the remaining two points j and k.
* For $`x\in\{i,j,k\}`$ fixing p and x leaves a triple that must fail already at threshold $`1/3`$. Indeed, after fixing a as well the remaining weight is below $`1/2`$ since $`w(p\mid a,x)>1/3`$.
* For x equal to i the failure must be at a. A failure at j would give three increments above $`1/3`$ by starting with a and k, then adjoining p, i, j in that order. Similarly for k. Hence $`w(a\mid p,i)>1/3`$.
* For x equal to j the failure cannot be at k, by starting with a and j and adjoining p, i, k. Thus the failure is at a or i. Starting with j, k and p, adjoin the failing point and then the other of a and i. Both increments exceed $`1/3`$.

Consequently $`w(p\mid j,k)\le 1/3`$. The other increments at a and i over j and k are also at most $`1/3`$ since $`w(C-p)\lt1/3`$. Now fix a as well. The increment at p is at most $`1/2`$ since adding i afterwards costs more than $`1/3`$. The increment at i is at most $`1/2`$ since adding p afterwards costs more than $`1/3`$ by $`w(p\mid a,j)>1/3`$. This is the desired triple, a contradiction.

## The block lemma

Suppose $`9\le N\le13`$. Put
```math
 U=1/N,\quad P=U+1/6,\quad D=U+1/3,\qquad
 b=\begin{cases}3& N\le10,\\4&N\ge11.\end{cases}
```
Take $`0\lt t\le U`$ with $`w(V)\le Nt`$. Let $`E=\{y:w(y)\le t\}`$ have size $`M\ge3`$. At most one member of E may be distinguished. There are disjoint sets B of size b and $`Y\subseteq E`$ of size three such that
```math
 \begin{aligned}
 w(x)&\le P,\qquad w(x\mid B)\le D &&(x\notin B),
 \\ w(y\mid B)&\le P,\qquad w(y\mid V\setminus Y)\le1/3 &&(y\in Y).
 \end{aligned}
```
One may choose a first element of Y, required to be the distinguished member if it lies in Y, so the other two have increments at most $`1/2`$ given their entire complement.

### Choosing B

The residual weight
```math
 R(A)=w(A)-t|A\setminus E|
```
is nondecreasing and supermodular, with total $`L\le Mt\le M/N`$. A point with $`w(x)>P`$ is mandatory in B. Each costs more than $`1/6`$ in R. The number h of mandatory points satisfies $`h\le N-M`$, and $`h\lt6M/N`$ if positive. In particular $`h\lt6N/(N+6)`$, so $`h\le b`$.

If $`M=3`$, keep $`Y=E`$. We have $`L\le1/3`$, so the bounds at D and at $`1/3`$ and $`1/2`$ hold. If there is a mandatory point, include it and fill B arbitrarily outside Y. A failure at P in Y would cost more than $`1/6`$ in addition to the mandatory point. Otherwise try two disjoint b-sets outside Y, possible since $`2b\le N-3`$. Failures at different points cost more than $`2P`$. Failures at the same y cost more than $`2P-R(y)\ge 2P-U>1/3`$ by supermodularity on the two sets enlarged by y. Thus a trial works.

Now $`M\ge4`$. We choose B including the mandatory points with
```math
 R(x\mid B)\le1/3\qquad(x\notin B),
```
which implies the D bound. Whenever filling places arbitrarily, prefer points outside E.

1. If $`h=b`$ take those points. For $`b=4`$ their residual cost exceeds $`2/3`$. For $`b=3`$, $`L\le(N-3)/N\le7/10`$ and their cost exceeds $`1/2`$. The bound follows.
2. Otherwise if $`L\le2/3`$ or $`h\ge2`$, fill the first $`b-1`$ places with all mandatory points and then as above. Use the one-position fact for the last place. Indeed at most $`2/3`$ remains. Prefer a point outside E if possible.
3. In the remaining case fill the first $`b-2`$ places, including the possible mandatory point. Use the two-position fact on the rest at threshold $`1/3`$. There are at least five points to choose from.

We record a detail of step 2. If $`M\in\{4,5\}`$, the first $`b-1`$ choices are outside E. Suppose a point in E is forced for the last place. Then
```math
 R((V\setminus E)\cup B)>1/3 .
 \tag{1}
```
Indeed after the first choices, at least $`N-M-b+1\ge2`$ points outside E remain. Draw arcs at threshold $`1/3`$ on the remaining points for R conditioned on the first choices, as in the one-position fact. All these outside points have outgoing arcs. There can be no directed path of length two on three distinct points and no two disjoint arcs. If some outside point has an arc to another outside point we have (1). Otherwise an outside point has an arc to a point of E, which must be a sink. A reverse arc would contradict the outgoing arc of a second outside point. Take this sink for the last place, giving (1).

### The number of candidates

Let C be the points y of $`E\setminus B`$ with $`w(y\mid B)\le P`$. Write $`c=|C|`$, $`k=|B\cap E|`$ and $`j=M-k-c`$ for the number failing. Each failure costs above P in R over B. Thus $`jP\le L`$, strictly if j is positive. After fixing the complement of C the remaining weight satisfies
```math
 A=w(V)-w(V\setminus C)=R(V)-R(V\setminus C)
 \le L-jP\le (c+k)/N-j/6 .
 \tag{2}
```
We check that $`c\ge3`$, and that A is at most $`1/3,1/2,5/6`$ when c is respectively $`3,4,5`$.

* If B contains all points outside E then $`j=N-b-c`$ and $`A\le1-jP`$. For $`N=9,10,11,12,13`$ the values of $`N-b`$ are $`6,7,7,8,9`$ respectively. In each case $`(N-b-2)P>1`$, and substitution gives the three claimed bounds.
* Otherwise $`k\le2`$, with $`k\le1`$ if $`M\le6`$ since then $`L\le2/3`$. For $`M=4`$ we have $`j\le1`$, and if $`k=1`$ then (1) leaves less than $`4/9-1/3`$, so $`j=0`$. For $`M=5`$ we have $`j\lt M/(1+N/6)\le2`$, hence $`j\le1`$. For $`M=6,7`$ we have $`j\le2`$. For $`M\ge8`$ we have $`j\le4`$ by $`jP\le1`$, and $`j=4`$ is possible only at $`N=13`$ with $`M=13`$, excluded here. This proves $`c\ge3`$.
* For $`c=5`$, (2) gives $`A\le7/9`$. For $`c=4`$ and $`j\ge1`$ it gives $`A\le6/9-1/6=1/2`$. If $`j=0`$ then $`M=4+k\le6`$, so $`k\le1`$. For $`k=0`$ use $`4/9`$, and for $`k=1`$ use $`A\le5/9-1/3`$ from (1).
* For $`c=3`$ and $`j\ge2`$, (2) gives $`A\le5/9-2/6`$. If $`j\le1`$ then $`M\le6`$ and $`k\le1`$. For $`j=1`$ use $`A\le4/9-1/6`$. For $`j=0`$ we must have $`M=4`$ and $`k=1`$, so apply (1).

### Leaving the last three

For $`c=3`$ keep all candidates. For $`c=4`$ use the one-position fact at threshold $`1/3`$ to leave three. The bound $`A\le1/2`$ handles the terminal pair in both cases. For $`c=5`$ with a distinguished candidate use the lemma at the start of this page. Otherwise, for $`c\ge5`$ choose five candidates without the distinguished point. After fixing the rest, use the two-position fact at threshold $`1/3`$ to leave three. Apply the one-position fact at threshold $`1/2`$ on this triple to choose its first point. This finishes the proof.
