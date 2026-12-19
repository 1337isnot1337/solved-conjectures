# A point in 22/23 of the members suffices

**Theorem.** Let $`\mathcal F`$ be a family of distinct subsets of $`[N]`$ in which the entire intersection of every two distinct members is a nonempty arithmetic progression (AP). Singletons and pairs count as APs. If some point belongs to at least $`22/23`$ of the members, then

```math
\lvert\mathcal F\rvert\le B=1+\binom N2+\left\lfloor\frac{N-1}{4}\right\rfloor .
```

This gives the exact maximum under that condition for every positive $`N`$. [Szabó's construction as presented by Yang](https://arxiv.org/pdf/2607.23004#page=3) has a point in every member. The result is partial progress on [Erdős problem 272](https://www.erdosproblems.com/272) and [Yang, Conjecture 1.3](https://arxiv.org/pdf/2607.23004#page=2).

Write $`n=N-1`$. A *hole at* $`p`$ is an unordered pair $`\{x,y\}`$ of distinct points other than $`p`$ for which $`\{p,x,y\}\notin\mathcal F`$. We prove two estimates.

* In any counterexample, **every** point has at least $`(n-1)(n-4)/6`$ holes. This uses a constraint on the steps of pairwise intersections and the [two-pair theorem](PAIRS.md).
* For an arbitrary family through $`p`$ with $`Q`$ holes the number of members of size at least three is at most

```math
\binom n2-\frac{3}{23}Q+\frac{3011}{2760}n
```

We also obtain the bound $`\binom n2-7Q/40+7n/2`$.

The second estimate uses Wu's weighted counting method. We give an all-size argument reducing the needed rectangles to squares and the squares to a short totient calculation. The combination of the two estimates rules out the stated proportion in a counterexample.

## 1. Two or three sets avoiding a point

Here is the geometric fact used in the first estimate. Let $`n\ge12`$ and let $`\mathcal A`$ be at least two members of such a family, on an integer interval of span $`n`$. Suppose that at most one point belongs to them all. Then at least one of the following holds.

1. Two members intersect in at most $`\lfloor n/6\rfloor+1`$ points.
2. Three distinct members have at most one point in common.

To prove this, suppose both alternatives fail. Write $`P_{ij}=A_i\cap A_j`$ for distinct indices and $`d_{ij}`$ for its step. Every $`P_{ij}`$ has at least $`\lfloor n/6\rfloor+2\ge4`$ points, so its step is less than six. We can assume there are at least three members.

For any prime power $`g`$ the relation

```math
i\sim j\quad\Longleftrightarrow\quad i=j\ \text{ or }\ g\nmid d_{ij}
```

is an equivalence relation. Indeed $`P_{ij}\cap P_{jk}`$ is a triple intersection, with at least two points. It is a progression of step $`\mathrm{lcm}(d_{ij},d_{jk})`$ and is contained in $`P_{ik}`$. Thus $`d_{ik}`$ divides that least common multiple, proving transitivity.

Suppose some step is $`g\in\{3,4,5\}`$. The cross-class pairs of the corresponding equivalence relation are exactly the pairs of step $`g`$, because no higher multiple can occur. These edges form a connected graph on all the indices. Two such edges sharing an index give progressions in the same residue class modulo $`g`$ by triple intersection. Hence all the step-$`g`$ progressions lie in one chain of length at most

```math
1+\lfloor n/g\rfloor\le 2\lfloor n/6\rfloor+2 .
```

Each is an interval of length at least $`\lfloor n/6\rfloor+2`$ in this chain. They have at least two points in common by comparing the latest start with the earliest end. Every index is incident with one of these edges, so these points are in every $`A_i`$, a contradiction.

Only steps one and two remain. By the same equivalence argument all step-two progressions, if any, have the same parity. Let $`u`$ be the latest start of a progression $`P_{ij}`$ and let $`z`$ be the least integer at least $`u`$ of this parity, taking $`z=u`$ if there is no parity constraint. We claim every $`P_{kl}`$ contains $`z`$. This holds for $`P_{ij}`$ itself and for every edge incident with $`i`$ or $`j`$, since its intersection with $`P_{ij}`$ has at least two points. For a disjoint edge, both $`P_{ik}`$ and $`P_{il}`$ contain $`z`$, which puts it in $`P_{kl}`$ as well.

Every $`P_{ij}`$ now contains at least one of $`z-2,z+2`$, by its length and step. One of these two points must lie in all the $`A_i`$. Otherwise take a member missing each point. If they are the same member use it and any other one. Their intersection would miss both points. This gives a second common point and proves the fact.

## 2. Counting holes

Suppose $`\lvert\mathcal F\rvert>B`$. We have $`n\ge12`$ by [Yang, Theorem 1.1](https://arxiv.org/pdf/2607.23004#page=2) for $`3\le N\le12`$. For $`N=1,2`$ the bound follows immediately by inspection. Fix **any** point $`p`$. By the [two-pair theorem](PAIRS.md) there are no two distinct intersecting pairs each meeting every member. Consequently at most one point belongs to all the members missing $`p`$. Otherwise joining $`p`$ to each of two such points would give two pairs as above. There are at least two members missing $`p`$, since a singleton in the family would give a common point and there is no empty member.

Apply §1 to the members missing $`p`$. This gives $`k=2`$ or $`3`$ of them with small common intersection. Assign each of the $`m`$ non-$`p`$ points outside this intersection to one of the $`k`$ members that omits it. Any two points assigned to the same member give a hole at $`p`$, since the corresponding triple would be disjoint from that member. By convexity,

```math
Q\ge\frac{m^2}{2k}-\frac m2.
```

If $`k=3`$ then $`m\ge n-1`$ and the bound is at least $`(n-1)(n-4)/6`$. For $`k=2`$ we have $`m\ge 5n/6-1`$ and the bound is at least

```math
\frac{25n^2}{144}-\frac{5n}{6}+\frac34
=\frac{(n-1)(n-4)}6+\frac{n^2}{144}+\frac1{12}.
```

## 3. The cost of a missing triple

We work with any subfamily consisting of the members through one point. Translate that point to zero, with ground $`[-l,r]\cap\mathbb Z`$ and $`l+r=n`$. Call a member *long* if its size is at least four. Let $`H`$ count all members of size at least three. In §3 a pair means a pair of distinct nonzero points in what follows. Call a pair *bad* if together with zero it is not an AP.

We follow [Wu, §4, input 2](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=12), specifically `foundations/theory/CLEAN_FINITE_GFL_V75_PROOF.md` §§2–3 and 6 in the [released materials](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/releases/tag/materials-v1). That argument gives a finite bound at weight $`33/40`$ for $`n\le9999`$ with linear coefficient less than $`18/5`$. We include the counting argument to specify the change in weights, the estimate for exceptional shapes and the new bound on the rectangles.

### Long nonprogressions

For a pair $`\{x,y\}`$ its hull is the smallest AP containing $`0,x,y`$, with endpoints the two extremes and step $`\gcd(\lvert x\rvert,\lvert y\rvert)`$. A pair in a member is *intrinsic* if its hull is not contained in that member. It is bad and occurs in no other member through zero, by the intersection requirement. Every nonprogression has such a pair. Indeed, take a nonzero point of least absolute value. If every hull with this point is present then every coordinate is a multiple of that least absolute value, and the hulls fill the whole grid between the extremes.

We need the single-pair classification of [Albayrak, Theorem 5.2](https://doi.org/10.5281/zenodo.24945214). The possibilities for a long nonprogression with only one intrinsic pair, up to multiplication by a signed nonzero integer, are

```math
\{-2,0,1,2\},\qquad\{0,1,2,4\},\qquad\{0,1,2,3,4,6\}.
```

Here is a derivation. Reflect so a point of smallest nonzero absolute value is $`a>0`$. If any point $`y`$ is not a multiple of $`a`$, then $`\{a,y\}`$ is intrinsic. A third nonzero point has its hull with $`a`$ present, giving a point $`v\in\{-a,2a\}`$ in the set. The hull of $`v,y`$ has step strictly below $`a`$ since $`a\nmid y`$, forcing another intrinsic pair. Thus we can scale to $`a=1`$.

There is exactly one point $`y`$ outside the consecutive block about zero, since each such point pairs intrinsically with 1. The block cannot contain $`-1`$ for the same reason. It is $`[0,b]`$ with $`b\ge2`$. If $`y\le-2`$, the present hull with 2 forces $`y=-2`$, and $`b=2`$ since 3 would give a second intrinsic pair. If $`y\ge b+2`$, the hull with 2 forces $`y=b+2`$ even. No integer from 2 to $`b`$ can be coprime to $`y`$. For even $`y\ge8`$ this fails at $`y/2-1`$ when $`4\mid y`$ and at $`y/2-2`$ otherwise. This leaves $`y=4,6`$.

The first shape has at most $`2\lfloor\min(l,r)/2\rfloor\le n/2`$ copies. The other two have at most $`\lfloor l/4\rfloor+\lfloor r/4\rfloor\le n/4`$ copies together, since for a fixed signed scale one is a nonprogression contained in the other.

Let $`U`$ be the union of intrinsic pairs from long nonprogressions. They are holes by privacy. For $`1/2\le w\le1`$, each such member with $`j`$ intrinsic pairs costs at most $`wj+(1-w)\mathbf 1_{j=1}`$ units, in the sense that this quantity is at least one. By disjointness the number of these members is at most

```math
w\lvert U\rvert+(1-w)\frac{3n}{4}.
```

### Long progressions

Group the long AP members by their actual step $`d`$. In units of $`d`$ their labels are the extents $`(i,j)`$ of the intervals $`[-i,j]`$, with $`i+j\ge3`$. Let $`L,R`$ be the two largest extents in the group, taken separately. A normalized pair is primitive when its coordinates have gcd one. Let $`V_d`$ consist of the physical pairs corresponding to primitive bad pairs covered by a member of this group. These are holes, since a bad rooted triple cannot meet the long AP in that entire triple. They have physical gcd $`d`$, so the sets $`V_d`$ are disjoint. They also avoid $`U`$ by privacy.

Write $`A(i,j)`$ for the number of nonnegative labels in the rectangle from $`(0,0)`$ to $`(i,j)`$ whose sum is at least three. Let $`P(i,j)`$ count all primitive bad pairs in $`[-i,j]`$. Put

```math
F(i,j)=A(i,j)-wP(i,j).
```

If there are $`s_d`$ actual labels, then

```math
s_d-w\lvert V_d\rvert\le F(L,R).
```

Indeed every same-sign pair of the rectangle is covered by a member attaining the corresponding extent. Any uncovered primitive bad pair is mixed, say $`\{-x,y\}`$ with $`x,y>0`$. Then $`x+y\ge3`$ and $`(x,y)`$ is a distinct missing label. Every uncovered primitive bad pair thus costs at least one missing label, and $`w\le1`$.

### From rectangles to squares

The key simplification is

```math
2F(i,j)\le F(i,i)+F(j,j).
```

To see it, write $`F`$ as the sum of two one-variable terms, the same function on each axis, and the double sum over $`1\le x\le i,1\le y\le j`$ of

```math
c(x,y)=\mathbf 1_{x+y\ge3}\left(1-w\mathbf 1_{\gcd(x,y)=1}\right).
```

This is the mixed contribution because $`\{-1,1\}`$ is the only primitive mixed pair giving an AP with zero. The array is symmetric and nonnegative. For $`i\le j`$ the difference $`F(i,i)+F(j,j)-2F(i,j)`$ is just the sum of $`c(x,y)`$ over $`i\lt x,y\le j`$.

Let $`G(t)=\max_{0\le j\le t}F(j,j)`$ for nonnegative integer $`t`$. We have $`G(0)=0`$. Since $`L\le\lfloor l/d\rfloor`$ and $`R\le\lfloor r/d\rfloor`$, summing the rectangle bounds gives

```math
\begin{aligned}
\sum_d(s_d-w\lvert V_d\rvert)
 &\le\frac12\sum_{d\ge1}\left(G(\lfloor l/d\rfloor)+G(\lfloor r/d\rfloor)\right)
\\ &\le\frac n2\sum_{t\ge1}\frac{G(t)-G(t-1)}t.
\end{aligned}
```

The second inequality counts the contribution of each increase at $`t`$ for the $`\lfloor l/t\rfloor+\lfloor r/t\rfloor\le n/t`$ eligible steps. This retains the separate lengths on the two sides of the root.

There are exactly $`\binom n2-Q`$ triples. All the pair counts from $`U`$ and the $`V_d`$ together sum to at most $`Q`$. Adding the long members gives

```math
H\le\binom n2-(1-w)Q+C_wn,\qquad
C_w=\frac{3(1-w)}4+\frac12\sum_{t\ge1}\frac{G(t)-G(t-1)}t .
```

## 4. Evaluating the constants

The first two squares have $`F(0,0)=F(1,1)=0`$. For $`t\ge2`$ put $`\Phi(t)=\sum_{h=2}^t\varphi(h)`$. Then

```math
A(t,t)=t^2+2t-5,\qquad P(t,t)=4\Phi(t)-2 .
```

Indeed six labels have sum less than three. The primitive pairs number $`\Phi(t)`$ on each side and $`2\Phi(t)+1`$ across the middle, from which we exclude the three primitive pairs giving APs with zero.

For completeness the tail bound uses only the elementary coprime count. By Möbius inversion,

```math
2\Phi(t)+1=\sum_{d\le t}\mu(d)\left\lfloor\frac td\right\rfloor^2
\ge\frac6{\pi^2}t^2-(3+2\log t)t.
```

Replacing floors by their arguments costs at most $`2t\sum_{d\le t}1/d`$ and extending the series costs at most $`t`$. For $`t\ge30000`$, $`6/\pi^2>0.607`$ and $`(3+2\log t)/t\le0.0008`$, the latter by monotonicity. Consequently $`P(t,t)\ge1.2124t^2-4`$ and $`F(t,t)\lt0`$ for $`w\ge33/40`$ there, since $`(33/40)\cdot1.2124=1.00023`$.

For $`w=20/23`$ the positive records of $`23F(t,t)`$ up to $`29999`$ are

| $`t`$ | 2 | 3 | 4 | 6 | 10 | 16 |
|---|---|---|---|---|---|---|
| $`23G(t)`$ | 29 | 30 | 77 | 149 | 205 | 229 |

Thus $`C_{20/23}=3011/2760`$. For $`w=33/40`$ we obtain

```math
C_{33/40}=\frac{1010930972463}{288843016000}\lt\frac72.
```

Run `python3 holes.py` with standard Python 3.10 or later. [The verifier](holes.py) computes the totients by the prime sieve, takes running maxima of the scaled integers, and checks both constants by rational arithmetic. It also compares the diagonal formula and rectangle inequality with direct enumeration on all rectangles up to 24 on each side.

## 5. Completing the proof

Let $`p`$ belong to at least $`22/23`$ of the members of a counterexample. There is no singleton, and at most one pair through $`p`$ by the two-pair theorem. Apply §§3–4 to the family through $`p`$. Its holes are exactly the holes counted in §2. We would have

```math
\frac{22}{23}(B+1)\le
1+\binom n2-\frac{3}{23}\frac{(n-1)(n-4)}6+\frac{3011}{2760}n .
```

But the left side minus the right side is

```math
1+\frac{20n+22\lfloor n/4\rfloor}{23}-\frac{3011}{2760}n
\ \ge\ \frac{13}{46}+\frac{49}{2760}n>0 .
```

This contradiction proves the theorem. The general case in which every point belongs to a smaller proportion of the family remains open in this work. The argument and code are self-checked, with no independent review or Lean verification.
