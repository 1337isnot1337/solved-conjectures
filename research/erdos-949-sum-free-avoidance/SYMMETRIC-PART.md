# The symmetric part must meet every coset of a small subspace

[Issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950) · [Erdős 949](https://www.erdosproblems.com/949) · [Prior comparison and checks](SYMMETRIC-REVIEW.md)

**Partial result, 12 December 2026.** Suppose $`S`$ is a sum-free set of reals. If fewer than continuum many $`s\in S`$ have $`-s\in S`$, there is a continuum-sized set $`A`$ such that $`A\cup(A+A)`$ misses $`S`$. We prove a stronger necessary condition on the original $`S`$ in any counterexample. It also applies at a singular continuum. The general question remains open.

## Statement

Let $`V`$ be a rational vector space of uncountable cardinality $`\kappa`$. Say that $`A\subseteq V`$ is good if $`S\cap(A\cup(A+A))=\varnothing`$, with repeated terms included. Assume $`S\cap(S+S)=\varnothing`$. Put

```math
R=S\cap(-S).
```

**Theorem.** If there is no good set of cardinality $`\kappa`$, then for every rational subspace $`W\le V`$ of dimension $`\kappa`$ there is a rational subspace $`H\le W`$ of cardinality below $`\kappa`$ such that

```math
 W=(R\cap W)+H.
 \tag{1}
```

In particular every coset of every $`K`$ with $`H\le K\le W`$ and $`|K|\gt |H|`$ contains $`|K|`$ members of $`R`$. Indeed the coset splits into $`|K|`$ distinct cosets of $`H`$. Also the rational span of $`R\cap W`$ has codimension less than $`\kappa`$ in $`W`$. Either consequence can be used by contraposition.

The usual [maximality argument](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) gives the covering with $`S`$. The assertion for $`R`$ requires a further step. A good set for the smaller forbidden set $`R`$ need not be good for $`S`$. Likewise the [reduction to a symmetric forbidden set](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/midpoint-profiles-and-rational-fibers.md) reflects the positive part, which can add points outside the given $`S`$. Here each point furnished by (1) and its negative must both be in the original $`S`$.

## 1. A shift that works at unbounded sizes

We may restrict to $`W`$ and replace $`S`$ by $`S\cap W`$. We write $`V`$ for this space in the proof. Call a set small if its size is strictly less than $`\kappa`$. Suppose throughout that no good set has size $`\kappa`$.

For a family $`\mathcal Y`$ of subsets of $`V`$, say its sizes are unbounded if $`\sup_{Y\in\mathcal Y}|Y|=\kappa`$. We allow an actual member of size $`\kappa`$.

**Shift lemma.** Suppose the sizes in $`\mathcal Y`$ are unbounded and

```math
 (Y+Y)\cap S=\varnothing \qquad(Y\in\mathcal Y).
 \tag{2}
```

There is one $`a\in V`$ for which the sizes of $`Y\cap(S-a)`$ are unbounded as $`Y`$ ranges over the family. There is no assumption on $`Y\cap S`$.

We only need the singular case, since for regular uncountable $`\kappa`$ the standing assumption already contradicts the [regular result](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md). Assume that $`\kappa`$ is singular. We adapt the [block argument](SINGULAR-BLOCKS.md). If no shift works, for each $`x\in V`$ there is a cardinal $`b(x)\lt\kappa`$ bounding $`|Y\cap(S-x)|`$ for all $`Y\in\mathcal Y`$. Put $`\mu=\mathop{\mathrm{cf}}(\kappa)`$ and let $`(\kappa_i)_{i\lt\mu}`$ be an increasing cofinal sequence of infinite cardinals below $`\kappa`$. At stage $`i`$ let $`P`$ be the union of the earlier blocks, each small with $`b`$ bounded on it by a cardinal below $`\kappa`$. Fewer than $`\mu`$ blocks have been used, so some infinite $`\rho\lt\kappa`$ bounds

```math
 |P|,\quad \mu,\quad \kappa_i,\quad b(0),\quad b(x)\quad(x\in P).
```

Take $`Y`$ of size at least $`\rho^+`$. Delete $`P`$ and the points lying in $`S-x`$ for $`x\in P\cup\{0\}`$. This costs at most $`\rho`$ points. From the rest take $`\rho^+`$ points and partition them by the first $`j`$ with $`b(y)\le\kappa_j`$. There are at most $`\mu`$ classes. One still has size $`\rho^+`$, since a union of $`\mu`$ sets of size at most $`\rho`$ has size at most $`\rho`$. Use this class as the next block. It is small because a singular cardinal is a limit cardinal. Its points individually avoid $`S`$ by the deletion with $`x=0`$. Its internal sums are protected by (2) and all earlier sums by the other deletions. The union is good of size $`\kappa`$, a contradiction.

## 2. Keeping both signs and fixing the center

Assume now that every $`Y`$ in an unbounded family satisfies

```math
 (Y+Y)\cap(S\cup(-S))=\varnothing .
 \tag{3}
```

Apply the shift lemma to obtain a fixed $`a`$. Apply it again to the family of the negatives of $`Y\cap(S-a)`$, allowed by (3). For one fixed $`b`$, the subblocks

```math
 Z_Y=\{y\in Y:y+a\in S,\ -y+b\in S\}
```

have unbounded sizes. Set $`h=(a+b)/2`$ and $`c=(a-b)/2`$. For every $`y\in Z_Y`$ we have $`y+c\in L_h`$, where

```math
 L_h=\{t:h+t,h-t\in S\}.
```

The set $`L_h`$ is symmetric. If $`t,u\in L_h`$ then $`t+u=(h+t)-(h-u)`$ is a difference of two points of $`S`$. No such difference lies in $`S`$ by sum-freeness. Thus $`L_h\setminus S`$ is good and is small. By symmetry $`L_h\setminus(-S)`$ is small as well. This gives a single small exceptional set $`L_h\setminus R`$, since $`h`$ was fixed **before** the deletion. The sizes of $`Y\cap(R-c)`$ are therefore unbounded.

In particular a finite number of simultaneous conditions can be imposed. If a family of index sets has unbounded sizes and carries finitely many injective maps to $`V`$ on each set, each image satisfying (3), then fixed shifts, one per map, put all the images of subblocks of unbounded sizes in $`R`$. Apply the preceding result successively to the images, restricting the index sets after each step. Injectivity preserves cardinality, and (3) persists on subsets.

## 3. A uniform bound and the covering

**Uniform claim.** There exist a small set $`C\subset V`$ and $`\rho\lt\kappa`$ such that for every $`Y`$ satisfying (3),

```math
 \big|Y\setminus(R+C)\big|\le\rho .
 \tag{4}
```

Take the cardinals from Section 1. Exhaust $`V`$ by increasing small sets $`C_i`$ indexed by $`i\lt\mu`$. If (4) fails, choose $`Y_i`$ of size $`\kappa_i`$ satisfying (3) and disjoint from $`R+C_i`$, by restricting a violating set. Section 2 would give one fixed translate meeting these sets in unbounded sizes. But the translate is missed from some index onward, and fewer than $`\mu`$ earlier small sets have bounded sizes. This proves (4).

Choose an inclusion-maximal good set $`A_0`$ by Zorn's lemma, and fix $`s\in S`$. Here $`S`$ is nonempty since otherwise $`V`$ is good. Let $`H_0`$ be the rational span of $`A_0\cup\{s\}`$. It is small. Every coset meets $`S`$. Indeed, if a coset $`D`$ were disjoint from $`S`$, it would be different from $`H_0`$. No $`x\in D`$ has a forbidden sum with $`A_0`$, so $`2x\in S`$ by maximality. This puts the entire coset $`2D`$ in $`S`$, impossible since two points there differ by $`s`$.

For $`x\in V`$, take $`u,v\in H_0`$ with $`x+u,-x+v\in S`$. Then

```math
 x+(u-v)/2\in L_{(u+v)/2}.
```

Each $`L_h`$ satisfies (3), since it is symmetric and all its pair sums avoid $`S`$. By (4), the set

```math
 E=\bigcup_{h\in H_0}\big(L_h\setminus(R+C)\big)
```

has size at most $`|H_0|\cdot\rho\lt\kappa`$. Taking $`H`$ to be the rational span of $`H_0\cup C\cup E`$ proves (1). The use of the **same** bound in (4) is essential. The union of an arbitrary small family of small sets can have size $`\kappa`$ at a singular cardinal.

The argument gives an affirmative answer for a forbidden set supported on one side of each pair of opposite points, and more generally whenever (1) fails on a subspace of full dimension. A symmetric counterexample would still have to be excluded to finish the problem.

## 4. A consequence for decompositions of the symmetric part

In the same notation, suppose that on some full-dimensional $`W`$ one can write $`R\cap W=\bigcup_{j\in J}R_j`$ with $`|J|\lt\kappa`$. Suppose also that for some small set $`D\subset W`$ and some infinite cardinal $`\eta\lt\kappa`$ one has

```math
 |R_j\cap(R_j+d)|\le\eta
 \qquad(j\in J,\ d\in W\setminus D).
 \tag{5}
```

Then the original $`S`$ admits a good set of size $`\kappa`$. In particular the symmetric part can be a union of fewer than $`\kappa`$ Sidon sets. **Cross-differences between different pieces and all incidences involving the rest of $`S`$ are unrestricted.**

Suppose instead that (1) holds. Take a subspace $`K\le W`$ containing $`H\cup D`$ of infinite dimension $`\lambda\lt\kappa`$ strictly larger than $`|H|,|D|,|J|`$. This is possible in the singular case. In each coset of $`K`$ choose more than $`|J|`$ representatives in $`R`$ in distinct cosets of the span of $`H\cup D`$. This is possible because the span has size below $`\lambda`$ and contains $`H`$. Two representatives are in the same $`R_j`$. Their difference $`d\in K`$ is outside $`D`$. There are $`\kappa`$ cosets of $`K`$ but at most $`|J|\lambda`$ choices for $`(j,d)`$, with at most $`\eta`$ pairs for each choice by (5). Their product is strictly below $`\kappa`$, a contradiction.

One can replace (5) by the following condition. For every sufficiently large cardinal $`\lambda_0\lt\kappa`$, there is a subspace $`U\le W`$ of dimension strictly between $`\lambda_0`$ and $`\kappa`$ on whose nonzero directions there is a single bound $`\eta_U\lt\kappa`$ for all the pieces. To see this, take $`\lambda_0`$ above $`|H|,|J|`$. In every coset $`b+U`$ assign to each $`u\in U`$ a shift $`h\in H`$ and index $`j`$ with $`b+u+h\in R_j`$. Two distinct $`u`$ have the same $`(h,j)`$. Use one such pair from each of $`\kappa`$ cosets of $`H+U`$, so distinct cosets supply distinct pairs and all differences belong to $`U\setminus\{0\}`$. Counting as above gives a contradiction.
