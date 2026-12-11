# A sharp bound with no common point and a linear allowance of exceptions

This is a partial result on [Erdős problem 272](https://www.erdosproblems.com/272). It addresses the case singled out in [Yang, §7, especially Remark 7.7](https://arxiv.org/pdf/2607.23004#page=11). The proof uses the [finite verifier](rectangles.cpp) described below.

Let $`\mathcal F`$ consist of distinct subsets of $`[N]`$ such that the entire intersection of any two **distinct** members is a nonempty arithmetic progression (AP). Singletons and pairs count as APs. Put

```math
n=N-1,\qquad B(N)=1+\binom N2+\left\lfloor n/4\right\rfloor.
```

**Theorem.** If at most $`\lfloor n/4\rfloor`$ members of size at least four fail to be APs, the maximum is $`B(N)`$. There is no further restriction on the triples or on intersection sizes.

The main result used in the proof is an exact maximum for a family with no common point.

**Proposition.** Suppose $`N\ge16`$, every member of size at least four is an AP, and the family has no common point. Then

```math
\lvert\mathcal F\rvert\le 1+\binom N2.
```

Equality holds for the family of all pairs and triples through 1 together with $`[2,N]`$. The intersection of each of the small members with the interval is a singleton or a pair. The interval removes the only common point.

**Proof of the theorem from the proposition.** The construction of [Szabó, §5](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) as written in [Yang, §2](https://arxiv.org/pdf/2607.23004#page=3) has only APs among its members of size at least four. The upper bound for $`N\le15`$ follows from the unrestricted small values of [Yang, Theorem 1.1](https://arxiv.org/pdf/2607.23004#page=2) and [Albayrak](https://doi.org/10.5281/zenodo.24894954), with $`N=1,2`$ immediate. Use the starred bound of [Yang, Theorem 1.4](https://arxiv.org/pdf/2607.23004#page=3) whenever all members contain a point. Otherwise no singleton is present.

For $`N\ge16`$ delete the exceptional long non-progressions. If the remaining members have no common point, the proposition leaves room to restore all the deletions. Otherwise let $`p`$ be a common point after the deletion. In the original family, all $`j\ge1`$ members missing $`p`$ are among the exceptions. Let $`C`$ be their intersection. Every actual pair through $`p`$ has its other point in $`C`$. We can enlarge the subfamily through $`p`$ by adjoining the singleton and at least $`n-\lvert C\rvert`$ missing pairs, so it suffices that $`j\le 1+n-\lvert C\rvert`$.

If this failed then $`\lvert C\rvert>1+n-j\ge1+3n/4`$, so $`C`$ contains an adjacent pair. In each of the $`j`$ exceptional members take the maximal interval of consecutive integers containing that pair. There is a point of the member outside this interval, since the member is not an AP. Such a point cannot occur in any other one of the $`j`$ members. Their intersection would be an AP containing both the adjacent pair and the point, hence an interval extending the chosen one. Thus there are at least $`j`$ distinct points outside $`C\cup\{p\}`$ (here $`j\ge2`$), a contradiction.

## 1. The AP inventory

We prove the proposition. Suppose to the contrary that $`\lvert\mathcal F\rvert\ge Z`$, where $`Z=2+\binom N2`$. The family contains no empty set or singleton. Write $`\mathcal S`$ for its pairs and triples. Call its APs of size at least four *long*.

Use the AP count from [Szabó](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf) in the finite form of [Wu, Lemma 3.1](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=6). For each step $`d`$, all long members of that step belong to one residue class since they intersect. In the ordered residue class they are intervals having a common point. There are at most $`\min(i,v+1-i)`$ intervals of length $`i`$ through such a point on a chain of $`v`$ points. Write

```math
f(v,a)=\sum_{i=a}^v \min(i,v+1-i),\qquad
R=\sum_{d=1}^{\lfloor n/3\rfloor} f(1+\lfloor n/d\rfloor,4).
```

Thus there are at most $`R`$ long members and $`\lvert\mathcal S\rvert\ge Z-R`$. We use

```math
Z-R>\max\left(27,2N-1,3\lfloor n/2\rfloor+3\right)
```

for $`N\ge16`$, and $`Z-R>29n`$ for $`n\ge400`$. The first is checked directly for $`16\le N\le400`$. For the large range, the sum in $`f(v,4)`$ is at most $`(v+1)^2/4-5`$ for $`v\ge4`$ by subtracting the first three terms. Hence

```math
R\le \frac{\pi^2}{24}n^2+n(1+\log(n/3)).
```

Use $`\pi^2/24\lt 0.412`$ and $`0.088n-1-\log(n/3)>29`$ at 400 and thereafter.

## 2. Finding the centre of the small members

We first show that all members of $`\mathcal S`$ contain some point $`p`$. This only requires a small calculation for fourteen values of $`N`$.

Suppose they have no common point. They have a two-point transversal. Otherwise, starting with the empty set, branch at each node of size below three by adjoining one point of a small member disjoint from the node. Each small member contains a child of any node it contains, by intersection. Thus every small member would be a distinct leaf at level three, giving at most 27.

There are at most three pairs in $`\mathcal S`$, since four intersecting pairs would form a star and every small member would have to contain its centre. There are at most $`3\lfloor n/2\rfloor`$ AP triples by the same chain argument as in §1. So $`\mathcal S`$ contains a non-AP triple. This excludes the full interval $`[N]`$ and reduces the AP inventory by at least one, as this interval was counted through every possible common point at step one.

Write $`\{u,v\}`$ for a transversal. At most $`N-1`$ small members contain both points. Removing the one transversal point from each remaining member gives two nonempty families $`P,Q`$ of sets of size one or two on $`M=N-2`$ points, according to which transversal point was removed. Every member of one family meets every member of the other. We have $`\lvert P\rvert+\lvert Q\rvert\ge Z-R+1-(N-1)\ge M+4`$.

If $`P`$ contains two disjoint sets then $`\lvert Q\rvert\le4`$. Two distinct members of $`Q`$ would give $`\lvert P\rvert\le M+1`$. Indeed, two disjoint sets have at most four transversals of size at most two. Two sets meeting at one point have at most the $`M`$ choices through that point and one other choice. If $`Q`$ had at least two members, then $`\lvert P\rvert\ge M`$. The members of $`Q`$ must intersect pairwise, and they cannot form a triangle since that would give $`\lvert P\rvert\le3`$. So they share a point. One of the two disjoint members of $`P`$ misses that point. It has to meet every member of $`Q`$ elsewhere, so $`\lvert Q\rvert\le2`$, giving a total at most $`M+3`$. Thus $`Q`$ has just one member, which must be a pair since a singleton would give $`\lvert P\rvert\le M`$. The same holds with the roles exchanged.

If neither family contains disjoint sets, each has at most $`M`$ members. Each therefore has at least four. Each is a star, since an intersecting family of pairs with no common point is a triangle and a singleton forces its point. The two centres must agree, since stars of this size about different centres would have disjoint representatives.

Consequently $`\mathcal S`$ lies in one of two families of size $`3N-5`$.

* In the **triangle** case, take a triple $`B`$ and all pairs and triples having at least two points in $`B`$.
* In the **exceptional triple** case, take a triple $`B`$, a point $`p\notin B`$, the triple $`B`$ itself and all pairs and triples containing $`p`$ and meeting $`B`$.

The second case comes from a one-member link, whose original triple is $`B`$. In either case at most $`h=3N-5+R-Z`$ of the listed small members can be missing. The only possible values with $`h\ge0`$ are $`16,17,18,19,20,21,22,23,24,25,26,27,29,31`$.

The function `templates` in [the verifier](rectangles.cpp) checks these fourteen sizes. Here are its precise rejection rules for a long AP $`A`$. Use the three edges of $`B`$ in the triangle case and the three pairs joining $`p`$ to $`B`$ in the other case. The base consists of the three or four specified points.

* For each edge disjoint from $`A`$, its pair and all its triple extensions by one point outside both the base and $`A`$ must be missing.
* For each edge contained in $`A`$, all its extensions by a point of $`A`$ outside the base giving a non-AP triple must be missing.
* In the exceptional triple case count $`B`$ too if it misses $`A`$.

The counted sets are distinct. For each possible number $`b=0,\ldots,h`$ of missing small members discard $`A`$ if the count exceeds $`b`$. For each step take the largest number of surviving APs containing a single point. Their sum over steps, plus $`3N-5-b`$, falls strictly below $`Z`$ for every choice of the base and $`b`$. This proves the assertion about $`p`$.

## 3. Counting the triples excluded at each step

Translate $`p`$ to zero so the ground set becomes $`[-L,R_0]`$ with $`L+R_0=n`$. A long member avoiding zero is called an avoider. There is at least one, since the entire family has no common point. Let $`a\ge4`$ be the least size of an avoider. Every actual two-point member must consist of zero and a point of a fixed smallest avoider. The two nonzero points of each actual triple must meet that avoider. We obtain the first of two bounds,

```math
\lvert\mathcal F\rvert\le a+\binom n2-\binom{n-a}{2}+R. \tag{1}
```

Following [Yang, §3](https://arxiv.org/pdf/2607.23004#page=4), assign the possible triple $`\{0,x,y\}`$ to the step $`d=\gcd(\lvert x\rvert,\lvert y\rvert)`$. For each $`d`$ put $`l=\lfloor L/d\rfloor`$ and $`r=\lfloor R_0/d\rfloor`$. On the line $`[-l,r]`$ in units of $`d`$, triples assigned to $`d`$ correspond to **primitive pairs**, meaning unordered pairs of distinct nonzero integers with coprime absolute values. Only $`\{-2,-1\}`$, $`\{-1,1\}`$ and $`\{1,2\}`$ give AP triples.

Let $`\Delta_d`$ be the number of long members of step $`d`$ minus the number of missing triples assigned to $`d`$. The second bound is

```math
\lvert\mathcal F\rvert\le a+\binom n2+\sum_{d=1}^{\lfloor n/3\rfloor}\Delta_d. \tag{2}
```

Steps with no long member contribute at most zero. For a step at which all long members contain zero, we use

```math
\Delta_d\le\mathbf1_{\min(l,r)\ge2}. \tag{3}
```

Indeed all primitive pairs covered by a long member, except for the three possible AP triples, are missing links. Apply [Yang, Lemma 3.3](https://arxiv.org/pdf/2607.23004#page=5), also proved by [Albayrak](https://doi.org/10.5281/zenodo.24899950). This is the only staircase inequality used here.

If the occupied residue class does not contain zero, every triple assigned to this step misses every long member of the step. Hence

```math
\Delta_d\le f(1+\lfloor n/d\rfloor,a)-Q(-l,r), \tag{4}
```

where $`Q(-l,r)`$ counts primitive pairs on the line. This case requires $`d>1`$.

## 4. Two rectangles when the residue class includes zero

Suppose now that the long members of step $`d`$ are on the line through zero and some avoid zero. Orient the line so all avoiders at this step lie on the positive side, interchanging $`l,r`$ if needed. They are intervals $`[i,j]`$ with

```math
1\le i\le w+1,\qquad s\le j\le r,
```

where $`w+1`$ is the greatest left endpoint and $`s`$ the least right endpoint. The two extrema are attained, perhaps by different intervals. We have $`w+1\le s`$ by intersection and $`a\le\min(r-w,s)`$ by length.

The long members at this step containing zero are intervals $`[-u,v]`$ with

```math
0\le u\le l,\qquad w+1\le v\le k,
```

since they must reach the avoider starting at $`w+1`$. Here $`k`$ is the greatest such right endpoint. Take $`k=w`$ if there is no such member. When $`k>w`$ we have $`l+k\ge3`$.

Let $`A`$ count all cells in the two rectangles, retaining even the cells that are too short. Put

```math
A=(l+1)(k-w)+(w+1)(r-s+1),\qquad h=\max(k,s),
```

and use the sets

```math
P=[-l,-1]\cup[1,k],\qquad T=[h+1,r],\qquad J=[w+1,\min(k,s)].
```

Intervals with inverted endpoints are empty. Let $`H`$ count all primitive pairs in $`P\cup T`$ except pairs joining $`J`$ to $`T`$. Then

```math
\Delta_d\le A-H-E, \tag{5}
```

where the small correction is

```math
E=\mathbf1_{w=0,\ k>0}
+\#\{(x,y):1\le x\le w,\ s\lt y\le r,\ y-x\le4,\ \gcd(x,y)>1\}.
```

**Proof of (5).** Map each pair counted by $`H`$ that actually occurs as a triple link to a different unoccupied cell.

* A pair entirely to the left of $`w+1`$ misses the avoider starting there. A pair entirely to the right of $`s`$ misses the avoider ending there. A link with a negative point and a point greater than $`s`$ also misses the latter.
* For $`1\le x\le w`$ and $`y>s`$, use the avoider cell $`[x+1,y-1]`$, which would miss the triple.
* A remaining mixed-sign pair in $`P`$ has the form $`\{-u,v\}`$ with $`v\ge w+1`$. Use the cell $`[-u,v]`$. If present, it would contain the whole triple, impossible for a non-AP triple. In the sole AP case $`\{-1,1\}`$ the cell is too short.
* A remaining positive pair in $`P`$ with a point greater than $`w`$ lies in the long member reaching $`k`$. Thus it can only be $`\{1,2\}`$. Use the too-short cell $`[0,2]`$, available since $`w\lt 2\le k`$.

This accounts for all pairs, since an edge from $`P`$ to $`T`$ with first point in $`J`$ was omitted. The maps occupy distinct cells. If present in the rectangle, $`[0,1]`$ is too short and unused. So are the avoider cells in the second term of $`E`$, as their corner pairs are nonprimitive. This proves (5).

## 5. A constant bound per step

We show that a step having an avoider contributes at most 12. A more useful part of the argument for the finite verification is that sufficiently large profiles cost nothing.

For (5), put $`b=k-w`$, $`c=r-h`$, $`m=l+k+c`$ and let $`Q`$ count **all** primitive pairs in $`P\cup T`$. Then

```math
A-H\le A+\lvert J\rvert c-Q
\le \left\lfloor\frac{(m+2)^2}4\right\rfloor-Q. \tag{6}
```

When $`k\le s`$, the middle expression before subtracting $`Q`$ is

```math
(l+1)b+(w+1)(c+1)+bc
=(l+c+1)(k+1)-l(w+1).
```

When $`k>s`$, put $`j=s-w`$. The expression is

```math
(l+1)b+(w+1)(b+c-j+1)+jc,
```

affine for $`1\le j\le b`$. At $`j=b`$ use the first calculation, and at $`j=1`$ it is at most $`(l+w+2)(b+c)`$. Each product bound has factor sum $`m+2`$.

For (4) take $`m=l+r`$ and the full line without zero for the set of $`m`$ points. Here $`1+\lfloor n/d\rfloor\le m+2`$. If the residue class is different from zero, we can bound the AP count by $`f(m+2,4)`$. This may exceed $`\lfloor(m+2)^2/4\rfloor`$ for large $`m`$, so in this case we use the extra information that both parts of the line are initial segments in absolute value.

In both cases at most $`\lceil m/q\rceil`$ points are divisible by a prime $`q`$. In (6) the bound follows from

```math
\lfloor l/q\rfloor+\lfloor k/q\rfloor+\lceil c/q\rceil\le\lceil m/q\rceil,
```

and in (4) we have the better bound $`\lfloor m/q\rfloor`$. No prime larger than $`m`$ can divide two points. The union bound thus gives the following respective upper bounds for (6) and (4), with $`q`$ running over primes at most $`m`$.

```math
U(m)=\left\lfloor(m+2)^2/4\right\rfloor-\binom m2
  +\sum_q\binom{\lceil m/q\rceil}2,
```

```math
V(m)=\left\lfloor(m+3)^2/4\right\rfloor-5-\binom m2
  +\sum_q\binom{\lfloor m/q\rfloor}2.
```

In (4) we have $`m\ge2`$ since $`d\le n/3`$. The bound for $`f(m+2,4)`$ from §1 therefore applies.

Direct calculation for $`m\lt512`$ gives $`U\le23`$ with $`U\le0`$ for $`m>61`$, and $`V\le7`$ on its domain. For larger $`m`$, use $`\sum_q q^{-2}\lt0.46`$ by summing through 128 and bounding the remaining series by $`1/128`$. Also $`\sum_{q\le m}1/q\le\log m`$ by comparison with the harmonic sum starting at two. The sum of the binomials in $`U`$ is at most $`0.23m^2+(m/2)\log m`$ by $`\lceil m/q\rceil\le m/q+1`$. Hence both bounds are at most

```math
-0.02m^2+2m+9/4+(m/2)\log m\lt0
```

for $`m\ge512`$, as seen by dividing by $`m`$ and differentiating.

For the remaining profiles of (5) with $`m\le61`$, set

```math
q(l,k,c)=\binom m2-
\sum_{p\le m,\ p\ \mathrm{prime}}\binom{\lfloor l/p\rfloor+\lfloor k/p\rfloor+\lceil c/p\rceil}{2}.
```

This lower bound for $`Q`$ remembers the three lengths in the divisibility estimate. The function `small_sieve` checks the following four inequalities on all nonnegative $`l,k,c`$ with $`l+k+c\le61`$.

```math
\begin{aligned}
\lfloor(m+2)^2/4\rfloor-q(l,k,0)&\le5 &&(c=0)
\\ (l+1)k+(k+1)c+1-q(l,k,c)&\le12
\\ kc&\le q(0,k,c) &&(l=0)
\\ k(l+1+c)-\mathbf1_{k>0}&\le q(l,k,c)+\lceil l/2\rceil &&(l>0).
\end{aligned}
```

When $`k\ge s`$, the union $`P\cup T`$ is the unbroken line with zero removed. Use the first inequality with $`(l,r,0)`$ and (6). When $`k\lt s`$ use the second inequality with the first calculation in (6), since

```math
\Delta_d\le(l+1)k+(k+1)c+1-lw-Q-\mathbf1_{w=0,\ k>0}. \tag{7}
```

This completes the bound 12 for steps with avoiders.

We will also need the following estimate when $`k\lt s`$.

```math
\Delta_d\le 1+w+c+\lceil l/2\rceil. \tag{8}
```

For $`m>61`$ this is automatic. Otherwise for $`l>0`$ combine (7) with the fourth inequality, using $`(l+1)w+\mathbf1_{w=0,\ k>0}\ge\mathbf1_{k>0}`$. For $`l=0`$ decrease $`k`$ to $`w`$ in the bound $`A-H-\mathbf1_{w=0,\ k>0}`$. This can only increase the bound. Indeed each removed positive index $`v\ge2`$ costs a cell and removes at least the primitive pair $`\{1,v\}`$ from $`H`$. The index one, if removed, is paid for by removing the indicator. At $`k=w`$ the bound becomes at most $`(w+1)(c+1)-q(0,w,c)`$. Use the third inequality.

## 6. Finishing the proof

Let $`D=\lfloor n/(a-1)\rfloor`$. Every step with an avoider is at most $`D`$.

**One possible avoiding step.** Suppose $`D=1`$ and $`n>61`$. The avoiders are ordinary intervals, so orient the line at step one as in §4. Every two-point member must meet every avoider. Its nonzero point is therefore in $`[w+1,s]`$, giving at most $`s-w`$ choices. For $`d\ge2`$ the sum of (3) is at most $`\lfloor l/2\rfloor`$, where $`l`$ is the left extent at step one. If $`k\ge s`$ then $`m=n>61`$ and $`\Delta_1\le0`$. Otherwise (8) with $`c=r-s`$ gives

```math
(s-w)+\Delta_1+\lfloor l/2\rfloor\le 1+l+r=1+n.
```

The same inequality holds in the first case. Adding $`\binom n2`$ gives a total below $`Z`$.

**Large ground sets.** For $`n\ge400`$, (1) gives $`a\ge30`$ since the small members number at most $`an`$ and more than $`29n`$. We may assume $`D\ge2`$. By (3) and §5,

```math
\sum_{d\le n/3}\Delta_d\le n/4+12D.
```

For $`30\le a\le 1+n/2`$, concavity and evaluation at both endpoints give $`(a-1)(3n/4-a)\ge12n`$. Thus $`a+n/4+12D\le n`$, and (2) contradicts $`\lvert\mathcal F\rvert\ge Z`$.

**Remaining sizes.** For $`16\le N\le400`$, use [the verifier](rectangles.cpp), function `rooted`. It skips the case of one possible avoiding step just proved. Here is the finite inequality it checks.

1. Vary $`L`$ from zero through $`\lfloor n/2\rfloor`$ by reflection. Vary $`a`$ from four through $`\max(R_0,1+\lfloor n/2\rfloor)`$, since an ordinary avoider is on one side and a larger step has this second length bound.
2. If (1) suffices, continue. Otherwise for each $`d\le n/3`$ take the maximum of (3), (4) if $`d>1`$, and (5) in both orientations when available. Write $`M_d`$ for these bounds, and put $`M_d=0`$ for $`d>n/3`$.
3. For (5), vary $`0\le k\le r`$, $`4\le s\le r`$ and $`0\le w\le\min(k,s-1,r-4)`$. Require $`k=w`$ or $`l+k\ge3`$. A profile contributes for every $`4\le a\le\min(r-w,s)`$. The function `rectangles` groups profiles by this upper endpoint and takes suffix maxima. Bounds below zero may be raised to zero, so omit $`m=l+k+r-\max(k,s)>61`$ by §5. In particular if $`l+r>61`$ the only retained profiles have $`s\ge r+l+k-61`$.
4. Use the resulting maxima in (2). For $`n\le61`$ take advantage of the pair bound at step one. In the maximum for this step only, subtract $`\max(0,a-(s-w))`$ from each value of (5) before maximizing. Indeed (2) allocates $`a`$ places for two-point members and in this case only $`\min(a,s-w)`$ are possible. The unadjusted $`M_d`$ remain available separately.

For clarity, let $`C(i,j)`$ count coprime pairs in $`[1,i]\times[1,j]`$, $`I(u,v)`$ count unordered coprime pairs in $`(u,v]`$, and $`Z(i)=C(i,r)-C(i,h)`$. The exact count in (5) is

```math
H=Q(-l,k)+I(h,r)+Z(l)+Z(w)
+\mathbf1_{k>s}\big(Z(k)-Z(s)\big).
```

This counts the two internal parts and all permitted edges between them. Both $`Q`$ and $`I`$ are evaluated by inclusion-exclusion from $`C`$, removing the diagonal pair $`(1,1)`$ where necessary.
The only cases still requiring a check have $`L=0`$, $`n\le60`$ and $`a\le6`$. Use `refinement`. Enumerate the possible shortest avoider $`W`$ (every $`a`$-term AP in $`[1,n]`$), and a subset $`Y\subseteq W`$ specifying exactly which two-point members $`\{0,y\}`$ occur. For each step through $`\lfloor n/2\rfloor`$ compute the following.

* Let $`H_d`$ count pairs in $`[1,n]\setminus W`$ with gcd $`d`$. All the corresponding triples miss $`W`$.
* Enumerate the long APs of step $`d`$ that meet $`W`$. Those not containing zero must have length at least $`a`$ and contain $`Y`$. Let $`T_d`$ be the largest number of these APs containing a single point. All actual APs of this step have such a point in common.

The total is at most

```math
\lvert Y\rvert+\binom n2+\sum_{d\le n/2}\min(M_d,T_d-H_d).
```

Use the unadjusted $`M_d`$ here since the pairs have been counted exactly. The largest final upper bound minus $`Z`$ over the rooted cases checked is $`-1`$. This completes the proof of the proposition.

## Verification and scope

Compile and run from this directory with GCC supporting C++17.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic rectangles.cpp -o /tmp/erdos272-rectangles
/tmp/erdos272-rectangles
```

The program uses integer arithmetic and no external data. The computed upper bounds minus $`Z`$ for the fourteen template sizes, in increasing order, are

```text
-14 -5 -24 -20 -32 -28 -35 -35 -83 -36 -49 -62 -69 -80
```

This is a self-checked written argument with finite calculations by OpenAI Codex in Cinna Davis's project. There is no independent review or formal verification. The cited small values and starred staircase theorem are inputs. The large-threshold computations of other authors are not needed. This result leaves open families with more than $`\lfloor n/4\rfloor`$ non-AP members of size at least four. In particular, a long non-AP member need not occupy either endpoint rectangle, even when it contains a long AP.
