# Pair differences suffice in the singular-cardinal criterion

[Problem 949](https://www.erdosproblems.com/949) · [Issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950) · [Checks and comparison](PAIR-CHECKS.md)

**Partial theorem, 12 December 2026.** The [sufficient condition of Dominik-O22, Sections 5–6](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bd/docs/zfc.md) controls differences of averages of $`2^{26}`$ points. Its partition version controls sets of up to $`2^{27}`$ indices. Here a bound on differences of two individual points suffices, with a fixed finite list of multipliers.

The main change is how we select midpoints. If there are too many forbidden sums in a block to keep a large independent subset, either many doubles are forbidden or there is a large star of forbidden sums. In a star we take midpoints with its center. All new pair differences are halves of old ones. We also use a fixed earlier conflict to compare scales. The general problem remains open.

## 1. Statement

Let $`V`$ be a rational vector space of singular cardinality $`\kappa`$, with $`\mu=\mathop{\mathrm{cf}}(\kappa)`$. Let $`S\subset V`$ be sum-free, including doubles. Call $`A`$ good if $`S\cap(A\cup(A+A))=\varnothing`$. Write

```math
 E_d=\{z\notin S:z-d,z+d\in S\},
 \qquad
 \mathcal D=\{p/2^j:1\le p\le64,\ 1\le j\le10,\ p,j\in\mathbb Z\}.
```

**Theorem.** Suppose that for each cardinal $`c\lt\kappa`$ there are $`\Theta\subset V`$ of size greater than $`c`$ and a cardinal $`\rho\lt\kappa`$ such that

```math
 |E_{r(x-y)}|\le\rho
 \qquad(x,y\in\Theta,\ r\in\mathcal D).
 \tag{1}
```

Then there is a good set of size $`\kappa`$.

**Partition consequence.** Suppose that for every coloring $`f:[\kappa]^2\to\mu`$ and every $`c\lt\kappa`$ some set $`I\subset\kappa`$ of size greater than $`c`$ has $`\{f(e):e\in[I]^2\}`$ bounded in $`\mu`$. Then the conclusion holds for every sum-free $`S`$.

Indeed each $`E_d`$ is good, since $`x+y=(x-d)+(y+d)`$ for $`x,y\in E_d`$. If there is no good set of size $`\kappa`$, all these sets are small, meaning of size below $`\kappa`$. Enumerate $`V`$ without repetition. Color a pair by the first index in an increasing cofinal sequence of cardinals below $`\kappa`$ that bounds all the counts in (1) for that pair. There are finitely many counts and $`E_{-d}=E_d`$. A bounded set of colors gives (1). This is a conditional implication. We do not assume this partition relation in ZFC.

## 2. Blocks and midpoints

Assume (1) and that no good set has size $`\kappa`$. A family has unbounded sizes if the supremum of its members' sizes is $`\kappa`$. We will use the [shift lemma](SYMMETRIC-PART.md) and the following version that locates a conflict inside the given sets.

**Conflict lemma.** For a family of good sets $`A_i`$ of unbounded sizes, there is a fixed $`a\in\bigcup_i A_i`$ such that the sizes of $`A_i\cap(S-a)`$ are unbounded.

This follows by the [block gluing argument](SINGULAR-BLOCKS.md). The proof of the shift lemma only uses bounds for $`x`$ in the union and for zero. Here the bound for zero is zero. If all bounds in the union existed, the construction there would give a good set of size $`\kappa`$.

Take an increasing family of small subspaces $`W_i`$ exhausting $`V`$, indexed by $`i\lt\mu`$. Let $`\lambda_i`$ be infinite cardinals below $`\kappa`$ increasing cofinally. Choose $`\Theta_i`$ of size $`\lambda_i`$ satisfying (1) with bound $`\rho_i\lt\kappa`$, shrinking if necessary. Write $`U_i`$ for the rational span of $`W_i\cup\Theta_i`$. Choose $`e_i`$ so that

```math
 (p e_i+U_i)\cap E_{r(x-y)}=\varnothing
 \qquad(1\le p\le64,\ p\in\mathbb Z,\ r\in\mathcal D,\ x,y\in\Theta_i).
 \tag{2}
```

For each $`i`$ the total number of excluded choices is bounded by
$`64|\mathcal D|\,|\Theta_i|^2\,|U_i|\max(1,\rho_i)\lt\kappa`$. This uses a common bound only within that one $`\Theta_i`$.

Start with the blocks $`X_i=e_i+\Theta_i`$. We keep unbounded sizes throughout. We may discard indices and restrict blocks to subsets provided the sizes remain unbounded. Every bounded initial segment of indices has bounded sizes. A **midpoint step** chooses one center $`a_i\in X_i`$ per retained index and replaces that block by the midpoints of $`a_i`$ with a subset of $`X_i`$.

For an integer $`1\le p\le64`$ and a fixed $`u\in V`$, write $`P(p,u)`$ for the condition

```math
 p(x+u)\in S \quad\text{for every retained }i\text{ and every }x\in X_i.
```

Once a finite list of these conditions holds, discard an initial segment to have every listed $`u`$ in $`W_i`$. Then each condition also holds at **all midpoints** of two members of the same block. Indeed after $`n`$ midpoint steps each point belongs to $`e_i+U_i`$ and each difference has the form $`2^{-n}(x-y)`$ for $`x,y\in\Theta_i`$. A failure at a midpoint puts the tested value in

```math
 (p e_i+U_i)\cap E_{p(x-y)/2^{n+1}},
```

contrary to (2) for $`n\le9`$. In particular the conditions survive the next step. We count the steps below.

A second interpolation costs **no** midpoint step. If $`P(p,u)`$ and $`P(p,v)`$ hold, impose $`P(p,(u+v)/2)`$ by restriction. Failure means the tested value belongs to $`E_{p(u-v)/2}`$, a fixed small set. The test is injective in the variable point, so the deletion has a uniform small bound on every block. Repeating finitely often gives interpolation at any fixed dyadic fraction. Taking differences of two resulting points of $`S`$ shows

```math
 t p(u-v)\notin S \qquad(0\le t\le1,\ t\text{ dyadic}).
 \tag{3}
```

Here dyadic means an integer divided by a power of two. The difference of elements of $`S`$ cannot belong to $`S`$.

## 3. Selecting a common endpoint

**Dichotomy.** Fix $`p\le32`$ and $`u`$. With restrictions and at most one midpoint step we can either impose $`P(2p,u)`$ or obtain unbounded sizes with

```math
 A_i=p(X_i+u),\qquad (A_i+A_i)\cap S=\varnothing .
 \tag{4}
```

If the points of $`A_i`$ whose doubles belong to $`S`$ have unbounded counts, restrict to those points. Otherwise delete them. Join distinct points of each remaining $`A_i`$ when their sum belongs to $`S`$. If the degrees are unbounded in $`\kappa`$ across the family, choose one center of large degree in each of a cofinal sequence of blocks, with degrees tending to $`\kappa`$. This can be done successively since the blocks have small sizes bounded on every initial segment. Take the midpoint step in $`X_i`$ at the preimage of the center, using the preimages of its neighbors. The sum condition is precisely $`P(2p,u)`$ on the resulting midpoints.

Otherwise one cardinal $`b\lt\kappa`$ bounds every degree. In each block of size $`\lambda\gt\max(b,\aleph_0)`$, greedily keep an independent subset of size $`\lambda`$. After $`\alpha\lt\lambda`$ choices at most $`|\alpha|(b+1)\lt\lambda`$ vertices are excluded. This gives (4) by restriction. No regularity of $`\lambda`$ is needed.

**Obtaining a condition at a prescribed scale.** For $`1\le p\le32`$ we can impose $`P(p,u)`$ for some fixed $`u`$ with at most one midpoint step. Apply the dichotomy at $`(p,0)`$. In (4) use the shift lemma to find a fixed $`a`$ with $`p x+a\in S`$ on subblocks of unbounded sizes. Take $`u=a/p`$. In the other case $`P(2p,0)`$ holds. For $`x,y`$ in the same block we then have $`p(x+y)\in S`$ by midpoint inheritance. Choose $`s\in S`$, possible since the empty forbidden set gives an immediate solution. Every sum from $`p X_i+s/2`$ is outside $`S`$ by sum-freeness. Apply the shift lemma to these sets and use $`u=(a+s/2)/p`$ for its shift $`a`$.

## 4. Comparing scales

Suppose $`P(p,u)`$ and $`P(p',v)`$ hold, with $`p\le32`$. Put $`m=(u+v)/2`$, $`l=p(u-v)/2`$ and $`r=p'/p`$.

**Rule.** If $`r`$ is dyadic and at most one, we can impose one of

```math
 P(p,m),\qquad P(2p,m)
 \tag{5}
```

with at most one midpoint step. We will also prove this for $`p=1`$ and $`p'\in\{2,3,5\}`$.

Use the dichotomy for $`(p,m)`$. The doubled condition suffices. In the other case take $`A_i=p(X_i+m)`$ as in (4). If $`A_i\cap S`$ have unbounded sizes, restrict to them for the first condition. Otherwise delete those points, retaining good sets of unbounded sizes. By the conflict lemma choose a fixed $`a`$ from their union such that the intersections with $`S-a`$ have unbounded sizes. After restriction we have

```math
 P(p,m+a/p),\qquad P(p,u).
```

Yet $`a=p(x+m)`$ for a point $`x`$ of one of the blocks before this last restriction. Hence

```math
 p(m+a/p-u)=a-l,\qquad r(a-l)=p'(x+v)\in S .
 \tag{6}
```

For dyadic $`r\le1`$ this contradicts (3), proving the first assertion.

For the additional ratios we show that whenever $`P(1,b)`$ and $`P(1,c)`$ hold,

```math
 q(b-c)\notin S \qquad(q=2,3,5).
 \tag{7}
```

By fixed-offset interpolation impose $`P(1,(b+c)/2)`$. Obtain $`P(32,w)`$ for a fixed $`w`$. Use the proved part of (5) three times with first condition $`P(32,w)`$ and second conditions at scale 1 with offsets $`b,(b+c)/2,c`$. The resulting three conditions have scales 32 or 64. Two agree in scale $`L`$ and their offsets differ, in the appropriate order, by $`(b-c)/j`$ for $`j=2`$ or $`4`$. In (3) take $`t=qj/L`$, which is dyadic and at most one. This proves (7). For $`p=1`$ and $`p'=q`$, equation (6) now contradicts (7) applied to $`b=m+a`$, $`c=u`$. The rule follows. The four extra midpoint steps for (7) are needed only along a branch ending in a contradiction.

## 5. Finishing the argument

Obtain $`P(1,u)`$ at some fixed offset. We first exclude, for $`q=2,3,5`$ and any fixed $`s\in S`$, the simultaneous condition

```math
 P(q,u+s).
 \tag{8}
```

The additional case of (5) gives a condition at offset $`u+s/2`$ of scale 1 or 2. Obtain $`P(8,w)`$ at some fixed $`w`$. Use the first case of (5) with this condition and each of the three conditions at offsets $`u,u+s/2,u+s`$. Their scales divided by 8 are dyadic and at most one. Among the three resulting conditions at scales 8 or 16, two have the same scale $`L`$. Their offsets differ by $`s/j`$ for $`j=2`$ or $`4`$ in the appropriate order. Now (3) with $`t=j/L`$ excludes $`s`$ from $`S`$, a contradiction.

Apply the dichotomy to $`(q,u)`$ successively for $`q=2,3,5`$. At the first stage $`2(x+u)\notin S`$. If the doubled condition $`P(4,u)`$ holds then $`3(x+u)\notin S`$, since adding $`x+u`$ would give $`4(x+u)`$. If we also reach $`P(6,u)`$ then $`5(x+u)\notin S`$ by adding $`x+u`$ and $`4(x+u)`$. All these deductions use sum-freeness. At the third stage $`P(10,u)`$ is impossible, since $`4+6=10`$.

Consequently some stage gives good sets $`A_i=q(X_i+u)`$ of unbounded sizes. Use the conflict lemma and write its fixed element as $`a=q(z+u)`$ with $`z`$ from one of the blocks. Then $`s=z+u\in S`$. The unbounded intersections with $`S-a`$ give exactly (8), the required contradiction.

For the step count, the initial condition takes at most one step. The three dichotomies take at most three more. The comparison to obtain the offset $`u+s/2`$ takes at most one, followed by at most four to obtain the scale 8 condition and the three comparisons. On the branch that proves (7) instead, the extra cost after the attempted comparison is at most four as well. Thus no branch uses more than nine midpoint steps. Every use of midpoint inheritance, including after the last step, is covered by (2).

This proves the theorem. A counterexample at singular continuum would in particular give a coloring of pairs by the indicated defect counts for which no arbitrarily large sets have bounded colors. The argument does not rule out that obstruction in ZFC.
