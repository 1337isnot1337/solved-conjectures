# Two pairs suffice for the sharp bound

For [Erdős problem 272](https://www.erdosproblems.com/272), call a family of distinct subsets of $`[N]`$ admissible when the intersection of any two distinct members is a nonempty arithmetic progression (AP). Singletons and pairs count as APs. Put

```math
n=N-1,\quad Z=1+\binom{N}{2},\quad z=\lfloor n/4\rfloor,\quad B=Z+z .
```

**Theorem.** If an admissible family $`\mathcal F`$ has at least two two-element members, then $`\lvert\mathcal F\rvert\le B`$. The same is true if there are two distinct two-element sets which intersect each other and each meet every member of $`\mathcal F`$.

The second assertion follows by adding both sets if missing. The bound is attained for every $`N\ge3`$ by [Szabó's construction](https://arxiv.org/pdf/2607.23004#page=3). It follows that a counterexample to [Yang's Conjecture 1.3](https://arxiv.org/pdf/2607.23004#page=2) can be assumed maximal with either a unique two-element transversal or none at all. Indeed, if a two-element transversal exists, first add it, then extend to a maximal admissible family. Every transversal of the new family meets that pair.

[Wu](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/blob/5677c4f71e1aff67062a141adc75a318878bb1f8/erdos272_arxiv_en.pdf#page=18) used the common avoider core and the reduction to one pair for large ground sets. See also §2 of `research_sources/CLEAN_SMALL4000_V130_PROOF.md` in [Wu's release](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold/releases/tag/materials-v1). [Albayrak](https://doi.org/10.5281/zenodo.24945214) settles Branch 3, which has two pairs joining a common interior point to the endpoints of the ground. Here the two pairs can lie anywhere, at every ground size. We use the [common point arguments](ANCHOR.md), in particular the simultaneous residue restrictions and the joint count with ordinary intervals. The final finite bound uses closure under selected arithmetic hulls, with a matching to pay for rooted APs.

The [C++17 verifier](pairs.cpp) checks the inequalities specified below. The proof is independent of the reported large-size thresholds.

## 1. Reductions and the triangle

Use the results of [Yang](https://arxiv.org/abs/2607.23004) and [Albayrak](https://doi.org/10.5281/zenodo.24894954) for a family with a common point or $`N\le15`$. Suppose from now on that $`n\ge15`$, there is no common point and $`\lvert\mathcal F\rvert>B`$. There is no singleton or empty member. Call a nonprogression *crooked*. We use the [common AP core lemma](CORE.md) and the inventory $`R(n)`$ of APs of size at least three in [§1 of the common point proof](ANCHOR.md).

The actual pairs form a star or a triangle. In the triangle case write the ground as $`[0,n]`$ and the three points as $`i\lt j\lt k`$. Each member contains at least two of the three points. There are at most $`n-1`$ crooked members through any given pair by the core lemma. Therefore there must be at least

```math
T=B+1-(3n-2)
```

APs of size at least three. For $`43\le n\lt800`$ direct evaluation gives $`R(n)\lt T`$. For $`n\ge800`$ the same follows from $`R(n)\le(1.645/4)n^2+n(1+\log n)`$.

For $`15\le n\le42`$ with $`R(n)\ge T`$ count **all** APs of size at least three through two or more of these points. For a pair $`a\lt b`$ the count is

```math
\sum_{d\mid b-a}\left((1+\lfloor a/d\rfloor)(1+\lfloor(n-b)/d\rfloor)-\mathbf1_{d=b-a}\right).
```

Sum over the three pairs and subtract twice the count through $`i,k`$ restricted to $`d\mid j-i`$. Denote the result by $`A`$. When $`A\ge T`$, take the least $`s\ge0`$ with $`\binom{s+2}2>A-T`$. The procedure `triangle` checks that $`i\ge s`$ and $`k\le n-s`$. All ordinary intervals of length at least $`n+1-s`$ contain all three points. At least one must occur, since there are $`\binom{s+2}2`$ of them. Take any subinterval $`J`$ of it of length $`n+1-s`$.

For each of our three pairs $`a\lt b`$, the number of crooked members containing it is at most

```math
\min\left(n-1,\ \sum_{v\in[0,n]\setminus J}
       \tau(\gcd(b-a,\lvert v-a\rvert))\right),
```

where $`\tau`$ counts positive divisors. Indeed the trace of such a member on $`J`$ is an AP of step $`d\mid b-a`$. Take the maximal consecutive run on this grid in the member extending that trace, and choose a point $`v`$ of the member outside the run. There must be one, and it is outside $`J`$. For the same $`d`$ two members cannot choose the same $`v`$, since their intersection contains $`a,b`$ and has step exactly $`d`$ on $`J`$ and hence throughout. This would extend both runs through $`v`$. Moreover, if several members choose $`v`$, **each** of their steps divides $`v-a`$. Intersection with any other of them gives an AP whose step is a multiple of the first member's step, by its trace between $`a,b`$. This proves the sum bound, including when only one member chooses $`v`$.

For each of the $`s+1`$ choices of $`J`$, the sum of the three bounds, $`A`$ and the three pairs is at most $`B`$ by `triangle`. This rules out the triangle.


## 2. An avoiding class with two common points

All $`P\ge2`$ pairs now contain the same point. Translate it to 0, with ground $`[-m,M]`$ and $`m+M=n`$. Call a member containing 0 *rooted*, and one missing 0 an *avoider*. The $`P`$ other endpoints all lie in every avoider. Write $`c`$ for the number of crooked avoiders and $`I`$ for the number of avoiding APs.

If there is only one avoider we are done by the [corollary for almost all nonprogressions through one point](ANCHOR.md). Otherwise the intersection $`L`$ of the avoiders is itself an AP. Indeed it is an intersection of APs and contains the $`P`$ endpoints. By the core lemma the crooked avoiders have at most $`n-\lvert L\rvert`$ members. Hence

```math
c+P\le n. \tag{1}
```

We can assume $`I>0`$. Otherwise remove the crooked avoiders, add the singleton and all missing pairs at zero, and apply Yang's starred bound using (1).

Every avoider of size $`a`$ bounds the number of rooted crooked members by

```math
K(a)=an-\binom{a+1}2
```

as in [§3 of the common point proof](ANCHOR.md). Order the avoider's points and group by first contact. Apply the common pair bound after removing earlier points. In particular

```math
K(a)+n+R(n)>B . \tag{2}
```

Use $`a_0`$ for the least $`a\ge3`$ satisfying (2). The largest step $`D`$ of an avoiding AP is at most $`\lfloor n/(a_0-1)\rfloor`$. This is at most 28 for $`15\le n\lt800`$ by `prepare_limits`. For $`n\ge800`$ it is at most 13. Indeed $`a\le n/14+1`$ is excluded by (2) since

```math
K(a)+n+R(n)
\le (1/14+1.645/4)n^2+n(3+\log n)\lt n^2/2 .
```

## 3. All the avoiding APs cross zero

Here only the AP avoiders need have points of both signs. Let $`G`$ be the lcm of their steps and take any $`b\in L`$. Their prescribed residues are those of $`b`$. Since there are two distinct common points we have $`G\le n`$.

Write $`f=\gcd(G,\lvert b\rvert)`$. Form the set $`Q`$ of divisibility-minimal divisors of $`G`$ not dividing $`f`$. They are powers of distinct primes. Each $`q\in Q`$ divides an actual step and gives an actual avoiding AP with no multiple of $`q`$. Every actual step is divisible by some $`q\in Q`$. Each rooted member must have a point not divisible by $`q`$ for each $`q\in Q`$.

Recall the argument of [§4 of the common point proof](ANCHOR.md). For a nonempty $`E\subseteq Q`$ reserve the $`V`$ pairs of nonzero points with a common divisor in $`E`$. Let $`U`$ count those reserved pairs for which the two sets of divisors in $`E`$ are incomparable. Write $`\delta`$ for the number of integers through $`\min(m,M)/2`$ divisible by no member of $`Q`$. That argument counts only rooted members against these pairs and uses only the stated nonmultiple requirement. Using (1) gives

```math
\lvert\mathcal F\rvert
\le n+I+\binom n2 - V+\lfloor U/3\rfloor+\delta .
```

It suffices to show

```math
I\le 1+z-\delta+V-\lfloor U/3\rfloor . \tag{3}
```

For $`n\ge800`$ use the large-size calculation of §4 with $`D`$ replaced by the upper bound 13. For clarity, let $`J`$ consist of the integers up to 13 divisible by some $`q\in Q`$. Take

```math
\begin{aligned}
a={}&\sum_{q\in E}q^{-2}
-\sum_{\substack{q,e\in E\\q\lt e}}(qe)^{-2}
-\frac{\mathbf1_{\lvert E\rvert>2}}3
\sum_{q\in E}q^{-2}\left(\sum_{e\in E\setminus\{q\}}e^{-1}\right)^2
-\frac12\sum_{d\in J}d^{-2},
\\ b_0={}& 5\sum_{q\in E}q^{-1}+\sum_{d\in J}d^{-1}.
\end{aligned}
```

The same estimates give $`2(V-\lfloor U/3\rfloor-I)\ge an^2-b_0 n`$. In particular a single modulus has at least $`n/q-2`$ nonzero multiples, accounting for the coefficient five. At each step $`d\in J`$ there are at most $`n^2/(4d^2)+n/(2d)`$ crossing APs of length at least three in one residue. The procedure `cross::tail` checks all nonempty choices of distinct-prime powers through 13. Taking $`E=Q`$ or a subset of size one or two gives $`a\ge0`$ and $`800a\ge b_0`$ in every case. It uses the same outward integer rounding as in the referenced proof. Since $`\delta\le z`$, this suffices.

For $`15\le n\lt800`$ the check `cross::verify` tries $`2\le G\le n`$ and each proper divisor $`f`$ of $`G`$. Now take

```math
J=\{d\mid G:d\nmid f,\ d\le\lfloor n/(a_0-1)\rfloor\}.
```

Here the notation $`d\mid G`$ requires $`d`$ to be a positive divisor. Require $`\mathrm{lcm}(J)=G`$. For any two common points at distance $`g\ge G`$, an AP of step $`d\in J`$ containing both has at most $`\lfloor(n-g)/d\rfloor`$ extra points available beyond them on the grid. The product bound for the two possible extensions gives

```math
I\le\sum_{d\in J}\left(\left\lfloor
   (\lfloor(n-G)/d\rfloor+2)^2/4\right\rfloor-\mathbf1_{d=G}\right).
```

For $`d=G=g`$ we subtract the disallowed pair. For $`d=G\lt g`$ the distance $`g`$ is at least $`2G`$, so the loss in the product already pays for that subtraction.

For $`z-\delta`$ count the integers through $`z`$ divisible by some member of $`Q`$. Use the same choices of $`E`$ as before and the bounds

```math
\begin{aligned}
V&\ge\sum_{q\in E}\binom{\lfloor n/q\rfloor-1}2
 -\sum_{\substack{q,e\in E\\q\lt e}}\binom{\lfloor n/(qe)\rfloor}2,
\\ U&\le\mathbf1_{\lvert E\rvert>2}
 \sum_{q\in E}\binom{\sum_{e\in E\setminus\{q\}}\lfloor n/(qe)\rfloor}2 .
\end{aligned}
```

The only unresolved profiles have $`Q=\{G\}`$ and $`\lfloor n/G\rfloor=3`$. The right side of (3) is at least two and $`I\le3`$. In the case $`I=3`$ the entire residue has four points and the APs are the two triples and the full four-point progression. The middle two points are the common pair, with opposite signs since both triples cross zero. Thus $`P=2`$.

Every two avoiders, crooked or otherwise, must intersect in an AP of step $`G`$. Indeed its step divides $`G`$ and every proper divisor of $`G`$ divides $`f`$, so any finer step would force zero. Each crooked avoider has a point outside its maximal consecutive run of step $`G`$ about the common pair. This point is private by the intersection property. It lies outside all four grid points, as the two outer points are adjacent to the common pair on that grid. Hence $`c\le n-4`$ and $`c+P\le n-2`$. This more than covers the one possible shortfall in (3).


## 4. An avoiding AP lies on one side

Reflect if necessary so that an avoiding AP is wholly positive. In the remainder of the proof take $`t=\max\min A`$ and $`u=\min\max A`$ over the **avoiding APs** $`A`$ only. Thus $`1\le t\le u`$. Write

```math
w=t-1,\quad r=u-t+1,\quad h=M-u,\quad x=m+w,\quad n=x+h+r.
```

The two common endpoints $`b,b+g`$ of two chosen pairs through zero satisfy $`t\le b\lt b+g\le u`$. In particular $`r\ge2`$. Every step of an avoiding AP divides $`g`$ and every such AP lies in the residue of $`b`$ at its step.

### The initial bound

Use §§5–7 of the [common point proof](ANCHOR.md) on the family with the $`c`$ crooked avoiders temporarily removed. Those arguments count the **rooted** crooked members with intrinsic pairs and the APs using their actual ranges of starts and ends. They require only the stated contact with the APs witnessing $`t,u`$, and a valid lower bound $`a_0`$ on the sizes of the AP avoiders. We use (2) for the latter. The term $`-(r-P)`$ in those bounds becomes $`c+P-r\le n-r=x+h`$ upon restoring the deleted members.

In particular with the notation of (6) and (7) there we have

```math
\begin{aligned}
\lvert\mathcal F\rvert-B
&\le J(t)+K_-(m,w)+w+h-\binom x2-\binom h2-z
  +\sum_{d\ge1} X_d+\sum_{d=2}^D E_d
\\ &\le W_D+x+h-z.
\end{aligned} \tag{4}
```

Here $`J(t),K_-(m,w)`$ have their meanings from §5 there. In this formula $`X_d`$ is the additional rooted cost at step $`d`$, zero for $`d>x`$. The term $`E_d`$ allows for the avoiding APs at that step.

For $`D\le28`$ the estimate on $`T_D^*`$ in §7 there holds with $`h\log28+27`$ in place of $`h\log22+21`$. This follows from the same expansion. Write $`L_x=\log x`$ for $`x\ge1`$. Including the two new linear terms gives for $`x\ge5000`$

```math
\begin{aligned}
W_D+x+h
&\le -.268x^2-.5h^2+.645xh+x(9+11L_x+2L_x^2)+7h+27
\\ &\le -.0599x^2+x(14+11L_x+2L_x^2)+52\lt0 .
\end{aligned}
```

For $`450\le x\lt5000`$ the smaller estimate in (8) there gives

```math
\begin{aligned}
W_D+x+h
&\le -.286x^2-.5h^2+.645xh+x(5+3L_x)+7h+27
\\ &\le -.0779x^2+x(10+3L_x)+52\lt0 .
\end{aligned}
```

Each last inequality follows by dividing by $`x^2`$ and checking at the lower endpoint. For $`0\le x\lt450`$ and $`h\ge1000`$ the upper bound $`-.5h^2+(.645\cdot450+7)h+450(5+3\cdot7)+27`$ is negative, also covering $`x=0`$.

### Finite ranges and residue counts

The procedure `lateral::verify` treats $`0\le x\lt450`$ and $`0\le h\lt1000`$. For each such choice maximize $`W_{28}+x+h`$ over $`0\le m\le x`$ using the stored exact values of $`G_\infty`$ from §7 of the common point proof. This bound is at most 125. Try every $`r\ge2`$ for which $`z=\lfloor(x+h+r)/4\rfloor`$ is strictly smaller. We can skip $`n\lt15`$ and require $`x+r,h+r\ge a_0`$ by the witnessing APs at $`u,t`$. Replace 28 by $`\min(r-1,\lfloor n/(a_0-1)\rfloor)`$ and require the same strict inequality. The remaining cases have $`n\le355`$.

For each such choice, try all $`m`$ and all $`D`$ through that upper bound. The function `Case::verify` computes the first line of (4) as in §8 of the common point proof. For clarity, let $`T_{d,y}`$ be the count of possible avoiding APs of step $`d`$ and residue $`y`$ with start at most $`t`$, end at least $`u`$ and size at least $`a_0`$. The case $`d=1`$ is included. The code uses the following successive bounds.

1. For $`d\ge2`$ use $`E_d=\max_y(T_{d,y}-\mathbf1_{y\ne0}X_d)`$.
2. Try each multiple $`g`$ of $`D`$ smaller than $`r`$. Put $`E_d=0`$ for $`d\nmid g`$.
3. Try $`t\le b\le u-g`$. Now for each $`2\le d\le D`$ dividing $`g`$ use
   $`E_d=\max(0,T_{d,b\bmod d}-\mathbf1_{d\nmid b}X_d)`$.
   For $`d=D>1`$ omit the maximum with zero, since that step occurs. Require $`T_{D,b\bmod D}>0`$.

If any bound is nonpositive the case is settled. For the rest compute

```math
I^*=\sum_{\substack{d\le D\\d\mid g}} T_{d,b\bmod d}\ge I .
```

This counts every possible avoiding AP once. The ordinary ones costed jointly with some pairs in (4) are included here because we now make a separate count from scratch.

### Three necessary contacts

The procedure `finish` uses three sets which every rooted member must meet.

* $`W`$ is the longest AP in the residue of $`b`$ at step $`D`$ containing $`b`$ and avoiding zero. This contains an actual avoider of step $`D`$.
* $`[t,M]`$ contains an actual avoider starting at $`t`$.
* $`[-m,u]\setminus\{0\}`$ contains an actual avoider ending at $`u`$.

The smallest of their sizes is $`s=\min(\lvert W\rvert,h+r,x+r)`$. Thus there are at most $`K(s)`$ rooted crooked members. Count the possible rooted APs of length at least three meeting the three sets. The function `rooted` does this directly. At step $`d`$ and left extent $`l`$ a multiple of $`d`$, require the right extent to reach $`t`$ and $`2d-l`$. If $`l=0`$ require $`d\le u`$. If the negative side does not yet meet $`W`$, require the right extent to reach the least positive multiple in $`W`$, or disallow this choice when there is none. If this AP count plus $`K(s)`$ is at most $`B-n-I^*`$ we are done by (1).

For $`D\nmid b`$ also use the least divisor $`q\mid D`$ with $`q\nmid b`$. Every rooted member contains a nonmultiple of $`q`$ since it meets $`W`$. Thus the single-modulus version of (3) applies even here. With $`a=\lfloor\min(m,M)/2\rfloor`$ we can discharge the case if

```math
I^*+a-\lfloor a/q\rfloor
-\binom{\lfloor m/q\rfloor+\lfloor M/q\rfloor}2\le 1+z .
```


## 5. A certificate by closure and matching

Here is a general way to certify upper bounds with any prescribed contacts. Suppose that all rooted members must hit each of a list of sets avoiding zero. We want an upper bound on rooted members of size at least three.

For a pair $`e=\{a,b\}`$ of nonzero points let $`H(e)`$ be the smallest AP containing $`0,a,b`$. Its step is $`\gcd(\lvert a\rvert,\lvert b\rvert)`$. A rooted set $`S`$ containing the pair but missing part of $`H(e)`$ has that pair privately among rooted members. Call such a pair intrinsic to $`S`$. Every rooted crooked set has one by [§3 of the common point proof](ANCHOR.md).

Choose a set $`F`$ of pairs. A rooted set is *closed* if for every $`e\in F`$ it contains, it contains $`H(e)`$. We check the following two properties.

1. Every closed rooted set meeting all contacts is an AP.
2. Among all rooted APs of length at least three meeting all contacts, all but $`j`$ are assigned distinct pairs in $`F`$ that they contain.

The count of rooted members of length at least three is then at most $`\lvert F\rvert+j`$. Each crooked member has an intrinsic pair in $`F`$ by the first property. These are all distinct and none can be used by an actual rooted AP. The second property therefore pays for the remaining members.

For property 1 it is unnecessary to examine arbitrary subsets. The closure of a starting set is obtained by repeatedly adding the required hulls for pairs in $`F`$. Stop as soon as no new point is added. Every closed superset of the starting set contains this closure, by induction. For each $`e\notin F`$ start at the closure of $`\{0\}\cup e`$.

* If the current set contains $`H(e)`$, stop this branch successfully.
* Otherwise take a contact not yet hit. Branch over every one of its points, adjoining the point and closing again.
* If every contact is hit and $`H(e)`$ is still missing, the current set itself violates property 1.

Indeed a closed crooked witness can be followed from one of its intrinsic pairs by choosing its points at every branch. Closure cannot introduce a point outside the witness. This proves sufficiency. The functions `close` and `visit` implement this test, keeping the root implicit. In `close` the work list consists of newly added points. When processing one of them it suffices to inspect incident pairs.

For reproducibility, `closure::Cover` starts with all pairs meeting all contacts. It tries to match possible rooted APs to these pairs and then extends the matching with further pairs contained in the APs. It adds the extra pairs used to $`F`$. The verifier explicitly checks the resulting assignment, so its optimality is immaterial. If the closure test produces witnesses, it adds their forced pairs, or one pair scoring highly among missing hulls, and repeats. These choices are only a search for the two properties. A successful return requires both checks on the same $`F`$ with $`\lvert F\rvert+j`$ within the specified budget.

Apply this with the three sets in §4 and budget $`B-n-I^*`$. Of 1,469 cases, six need a final split. All six have

```math
n=15,\quad m=0,\quad t=5,\quad u=11,\quad
D=2,\quad b\text{ odd},\quad I^*=34 .
```

If even one candidate avoiding AP is absent we can increase the budget by one. Otherwise the step-two avoider $`\{5,7,9,11\}`$ occurs, so use it in place of $`W`$ with the original budget. The checks succeed in both cases. This proves the theorem.

## Reproduction

Keep [anchor.cpp](anchor.cpp) beside [pairs.cpp](pairs.cpp). The latter uses the former for the inventory, the rounded tail inequalities and the arithmetic functions in (4). Run the following with GCC.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic pairs.cpp -o /tmp/pairs272
/tmp/pairs272
```

Expected output follows.

```text
Triangles: 189 interval refinements
Crossing: 137582 profiles, 96 four-point cases, 191 tail checks
One side: peak 125, through n=355, 3072233 profiles, 55374 detailed, 1469 covers, 6 final splits
```

The same counts were obtained with `-O2 -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all`. The common point verifier was also rerun with its original counts. This is a self-checked partial result without independent review or Lean verification. The unrestricted conjecture remains open in this work.
