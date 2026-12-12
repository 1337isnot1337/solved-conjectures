# Intervals of non-jumps below 4/9 for 3-graphs

[Tree estimates](TREE.md) · [A second construction](CUTS.md) · [Sources and checks](REVIEW.md) · [Issue 1546](https://github.com/1337isnot1337/solved-conjectures/issues/1546)

**Theorem.** For simple 3-uniform hypergraphs,

1. There is a nondegenerate interval of non-jumps contained in $`(2/5,81/200)`$;
2. There is an $`\varepsilon>0`$ such that every number in $`[4/9-\varepsilon,4/9)`$ is a non-jump.

This disproves [Liu and Mubayi, Conjecture 1.2, p. 3](https://arxiv.org/pdf/2605.13567v1#page=3). Together with [Li and Liu v2, Theorem 1.1(iii)](https://arxiv.org/pdf/2610.07049v2#page=2), the second assertion extends the known interval ending at one to the left of $`4/9`$. Our proof of both assertions is independent of that theorem. It does not determine the first non-jump.

## 1. Outline and normalization

Build a rooted binary tree of triples. At selected nodes we may stop the tree and put a fixed finite graph instead. This strictly increases the optimum. The change has size comparable to the cube of the mass reaching that node.

The key is to bound how fast child masses can decrease at a maximum. We will have lower and upper ratios $`p,q`$ satisfying $`2p^3>q^3`$. The total variation available at the next depth then outweighs one decision at the current depth. This supplies an interval. A second argument places many such trees in a single graph and overlaps the intervals for successive numbers of parts.

Write $`P_H`$ for the sum over edges of the products of their three weights. Set $`\lambda(H)=\sup P_H`$ for nonnegative weights of sum one. For countable graphs we can allow all summable weights or restrict to finite support, since truncation and rescaling give the same supremum. Indeed, if a set of vertices carries total mass $`m`$, the terms using at least one of them contribute at most $`m/2`$.

**Interval criterion.** If $`\lambda`$ values of countable 3-graphs contain $`[l,r]`$ with $`l\lt r`$, every number in $`[6l,6r)`$ is a non-jump. For a point $`\alpha`$ in this last interval and proposed jump size $`\delta>0`$, take a countable graph with $`\alpha\lt6\lambda\lt\alpha+\delta`$. Restricting to a finite vertex set supporting a sufficiently good test weighting gives a finite induced graph $`H`$ still satisfying the strict inequalities. Blow-ups in the proportions of a maximizing weighting of $`H`$ have densities tending to $`6\lambda(H)`$, exceeding $`\alpha`$ by a fixed positive amount for all large sizes. Any $`m`$ vertices span at most $`m^3\lambda(H)`$ edges by their class proportions. Choose $`m`$ large enough that $`m^3\lambda(H)/\binom m3\lt\alpha+\delta`$. This rules out the proposed jump.

## 2. Trees with optional stops

Use the tree of [Section 1 of the tree estimates](TREE.md#1-a-binary-tree). At a continuing node, put an edge on the node and every pair crossing the two child subtrees. Also put an edge on the node, a child and any proper descendant of that child. At a **stop**, replace the whole subtree by the node and six new leaves with all triples on the node and two of the leaves. The stops are prefix-free, meaning that no stop is an ancestor of another. Leaves at a stop belong to the subtree in all ancestor rules. All edges have a unique shallowest vertex.

At a node of total subtree mass one, write $`t`$ for the root mass and $`s=1-t`$. A stop has maximum at fixed $`t`$ equal to

```math
H(t)=\frac{5}{12}ts^2
```

by giving the six leaves equal weights. Recall from the tree estimates

```math
g=\frac1{15},\quad
A(t)=g-\frac1{10}(t-1/5)_+^2,\quad
V(t)=\frac{3ts^2}8+\frac{gs^3}{4},\quad
L(t)=\frac{3ts^2}8+\frac{3s^3}{256}.
```

The upper bound $`A(t)`$ on the tree value still holds with any stops. For the additional base case, $`H\le A`$ follows by the same substitution $`t=(l+rw)/(1+w)`$ used there. The coefficients of $`M(1+w)^3(A-H)`$ in ascending order on the intervals $`[0,1/5]`$ and $`[1/5,1]`$ are respectively

```math
M=300:\ (20,35,20,4),\qquad M=375:\ (5,-25,51,1).
```

The second quadratic part has negative discriminant. The induction for continuing nodes is unchanged.

### Conditional maxima

For any such tree $`T`$ and $`\kappa\ge3/4`$, put

```math
W_T(\kappa)=\sup\big(P_T+\kappa t(1-t)\big)
```

at total mass one. At a continuing root, [Section 2 of the tree estimates](TREE.md#2-a-parent-that-forces-a-split) still gives

```math
0.37\lt t\lt0.65,\qquad
s/4\lt a,b\lt3s/4,\qquad
t/a,t/b>3/4 \qquad (1)
```

for a weighting within $`10^{-5}`$ of the supremum. Here $`a,b`$ are the child subtree masses. Indeed that argument uses only the upper bound $`A`$ for each child and the test value $`L(t)`$. A stopped child with root fraction $`1/2`$ gives $`H(1/2)=5/96>3/64`$, so the test remains available.

The supremum is attained. To see this, take a maximizing sequence and use [the subtree replacement argument](TREE.md#4-propagation-down-the-tree). At a subtree of mass $`m`$ with parent vertex weight $`x`$, the normalized parameter is $`x/m`$, and its deficit is at most the global deficit divided by $`m^3`$. For each fixed depth $`d`$, (1) therefore propagates through all continuing nodes above depth $`d`$ once the global deficit is small enough. Use the lower mass bound $`12^{-d}`$ along paths that have not stopped. The total mass at or below depth $`d`$ in the binary part of the tree, including the subtrees rooted there, is at most $`0.63^d`$. The leaves of earlier stops form a finite set for each $`d`$. Thus no mass is lost in a coordinatewise convergent subsequence. The limit attains the supremum by the truncation bound in Section 1. At a maximum, each positive-mass subtree maximizes its own conditional objective.

### Sharper ratios at a maximum

We give the details because the comparison of two consecutive depths needs more than (1). All terminating decimals in the estimates are exact.

At a continuing root keep the proportions below it fixed as $`t`$ varies. Write the polynomial as

```math
P_T=ts^2 E+s^3 F .
```

The child fractions in (1) and the recursion in the tree estimates give $`E\le3/8`$ and $`F\le7g/16`$. At a stop use $`E=5/12,F=0`$. The derivative equation at a maximizing root is

```math
\kappa(1-2t)=s(3t-1)E+3s^2 F. \qquad (2)
```

It is interior by (1) or by the explicit stop formula. A stop has $`1/3\lt t\lt1/2`$ by the derivative signs. At a continuing root (1) and (2) give $`t\le1/2`$.

In both cases $`t>0.43`$. Otherwise the left side of (2) is at least $`0.75(1-2\cdot0.43)`$. On the right use $`s(3t-1)\le0.57(3\cdot0.43-1)`$. For a continuing root add at most $`3(0.63)^2(7g/16)`$ to the first term. Both upper bounds are strictly too small.

At a continuing root, comparing $`L(t)`$ with the split upper bound in the tree estimates now gives

```math
\frac{(a-b)^2}{s^2}\le
\frac{(g-3/64)s}{t/2-3gs}
\le \frac{(g-3/64)\cdot0.57}{0.43/2-3g\cdot0.57}
\lt (0.34)^2 .
```

Thus $`a,b\le0.67s`$, giving $`t/a,t/b\ge0.43/(0.67\cdot0.57)>1.1`$. At every node below the initial root, (2) then gives $`t>0.45`$. Indeed if $`t\le0.45`$ the left side is at least $`0.11`$, while the right side uses $`s(3t-1)\le0.55(3\cdot0.45-1)`$ and $`s^2\le(0.57)^2`$.

Consider a continuing node **below** the initial root. Normalize to mass one again, and take $`a\ge b`$. Write $`u,v`$ for the root fractions of the children and $`P_L,P_R`$ for their normalized internal values. We have

```math
0.048\lt P_L,P_R\lt0.057 .
```

For a stop use $`H`$ on $`[0.45,0.5]`$. For a continuing child compare with $`L`$ from below and $`V`$ from above on the same range. All three functions are decreasing there. Keeping $`t`$ and the internal proportions fixed, transfer mass between the two children in recursion (1) of the tree estimates. At the maximum the derivative is zero. Put $`e_u=(u-1/2)^2`$ and $`e_v=(v-1/2)^2`$. This gives

```math
(t/2-3sP_L)(a-b)
=2t(be_v-ae_u)+3b^2(P_L-P_R).
```

Use $`b\le s/2`$, $`e_v\le0.0025`$ and the preceding bounds to obtain

```math
\frac{a-b}{s}
\le\frac{0.5\cdot0.0025+(3/4)\cdot0.55\cdot0.009}
{0.45/2-3\cdot0.55\cdot0.057}
\lt0.04 .
```

Since $`0.5\le s\le0.55`$, every child at these splits takes a fraction between

```math
p=0.24\qquad\text{and}\qquad q=0.29,\qquad 2p^3>q^3. \qquad (3)
```

The initial root still has the coarser bound (1).

## 3. Overlapping the choices

If a continuing node is changed to a stop, preserve the total mass there and the node's root mass. All external contributions are unchanged. At the original maximum the new internal value at total one exceeds the old one by at least

```math
H(t)-V(t)=s^2(t/24-s/60)\ge1/500
```

since $`0.43\le t\le0.5`$. Thus a stop at depth $`j\ge1`$ raises $`W_T(\kappa)`$ by at least

```math
c_0 p^{3(j-1)},\qquad c_0=\frac{1}{500\cdot 12^3},
```

by (1) and (3). Conversely, at a maximum with this stop, one can undo it, preserving both masses, and lose at most $`g q^{3(j-1)}`$. The comparison works simultaneously for any collection of pairwise incomparable nodes. Use their disjoint subtrees, and add the bounds. For infinitely many changes the sums converge, or one can take finite truncations using the uniform tail mass bound.

Choose a prefix-free list of potential stops, with

```math
m_j=\lfloor 2^j/j^2\rfloor
```

positions at each depth $`j\ge J`$. This is possible for large $`J`$ since $`\sum_{j\ge J} m_j 2^{-j}\lt1`$. At each depth place the required nodes outside the descendants of all earlier choices. List them in nondecreasing depth. Each is independently kept as a continuing node or changed to a stop, leaving everything else unchanged.

Given a finite prefix of these decisions, the least value is realized by continuing at every remaining position and the greatest by stopping at every remaining position. When the next position has depth $`j`$, putting a stop there and continuing everywhere later gives an increase over the least value of at most $`g q^{3(j-1)}`$. Continuing there and stopping everywhere later gives an increase of at least $`c_0 m_{j+1}p^{3j}`$. Choose $`J`$ once so that

```math
g q^{3(j-1)}\le c_0 m_{j+1} p^{3j}\qquad(j\ge J).
```

This is possible by (3). Hence the two child intervals overlap. Their widths tend to zero uniformly, since the contribution still undecided at depths $`j\ge k`$ is at most

```math
\sum_{j\ge k} g 2^j q^{3(j-1)}\longrightarrow0 .
```

Consequently every point between the two extremes is realized by some infinite string of decisions. Follow a child interval containing the point at each step. The resulting tree has value in every one of those intervals.

**Uniformity in the external parameter.** The comparisons hold pointwise for every $`\kappa\ge3/4`$. In particular the same prefix comparisons and uniform shrinkage persist if we use several copies of the **same** tree, multiply each $`W_T(\kappa_i)`$ by a nonnegative coefficient of bounded total, add a term independent of the decisions and take a supremum over these parameters on a common domain. Indeed each endpoint comparison holds before the supremum. For example the least value with a stop now is at most the greatest with continuation now, pointwise and hence also after the supremum. The difference from the all-continuing to the all-stopped tree is at least a fixed $`\delta>0`$ at every $`\kappa\ge3/4`$, by using just one position at depth $`J`$.

## 4. An interval below 0.405

Use the attachment from [Section 3 of the tree estimates](TREE.md#3-attaching-the-tree), with **eight** ordinary singleton parts in place of ten. There are ten parts in total besides the apex. Two are the root and the remaining vertices of the variable tree. Put in the tree's internal triples as before. Let $`z`$ be the apex mass, $`s=1-z`$ and $`x`$ the total tree mass.

For every choice of stops the value at total one, multiplied by 27, is at least

```math
2(1-1/10)+27(3/64)(2/15)^3=1803/1000.
```

Use $`z=1/3`$, ten equal parts, and the root-half test from Section 2. When $`x\ge4z/3`$, the endpoint bound in the tree estimates still applies because it discarded the singleton penalty. Even after multiplying by 27 this is at most

```math
\max\{27g,1729937/960000\}\lt1803/1000.
```

When $`x=0`$ the eight-part cone gives at most $`2(1-1/8)`$ in the same units. By the uniform continuous upper bound in (3) of the tree estimates, with the singleton denominator changed from 20 to 16, we may restrict the optimization for every tree to a common domain $`x\ge x_0>0,\ z/x\ge3/4`$. There the actual optimization over the tree gives the value

```math
z\left(\frac{s^2}{2}-\frac{(s-x)^2}{16}-\frac{x^2}{2}\right)
+x^3 W_T(z/x)
```

after equalizing the singleton weights. The remaining supremum therefore fills an interval by Section 3. Its width is at least $`x_0^3\delta>0`$. The same square completion as in the tree estimates gives the upper bound

```math
27\lambda\le 2\left(1-\frac{1}{8+90/29}\right)=293/161.
```

Multiplying the two bounds for $`27\lambda`$ by $`2/9`$ places the density interval strictly between $`2/5`$ and $`81/200`$. The interval criterion proves the first assertion.

## 5. Extending the interval just below 4/9

Fix a positive integer $`b`$ so large that $`b\delta>8`$. For every sufficiently large integer $`D`$ make a cone whose apex has the complete $`D`$-partite graph as its link. Group its parts into the following blocks.

* $`b`$ blocks of two parts, each hosting a copy of the same tree as in Section 4 with its root as one part and all other vertices as the second part.
* $`a`$ blocks of three singleton parts, each carrying the triple on its three vertices.
* $`D-2b-3a`$ remaining singleton parts.

Include the indicated internal triples and no others except through the apex. Here $`0\le a\le\lfloor(D-2b)/3\rfloor`$. We need estimates uniform in $`a`$ and the decisions, with $`b`$ fixed.

### Masses of the blocks

At an optimum the apex mass tends to $`1/3`$ and every block of $`k_i`$ parts has total mass

```math
x_i=k_i(1-z)/D+O(D^{-2}),\qquad k_i\in\{1,2,3\}. \qquad (4)
```

Here and below a remaining singleton counts as a one-part block. To justify existence, first maximize over block totals and the apex. For fixed masses the contribution internal to a tree and the part of the cone sensitive to its root fraction have a supremum continuous in the masses. This follows by taking the supremum of $`x_i^3 P_T+z x_i^2 t(1-t)`$ over normalized tree weights, since all coefficients are bounded. The outer optimization is on a compact simplex. We will see that the parameters at its maximum allow attainment inside the trees by Section 2.

Put $`s=1-z`$. The cone alone gives $`(2/27)(1-1/D)`$. Since the penalty for a block is at least $`z x_i^2/(2k_i)`$ and its internal contribution is at most $`g x_i^3`$ for a tree and $`x_i^3/27`$ for a single triple, the full value is bounded by

```math
\max\left\{\frac{zs^2}{2},
\frac{zs^2}4+g s^3,\ \frac{zs^2}3+\frac{s^3}{27}\right\}.
```

Indeed in the corrections to $`zs^2/2`$ take $`x_i^3\le s x_i^2`$, replace the coefficient of each $`x_i^2`$ by the largest of zero and the two possible upper coefficients, and use $`\sum x_i^2\le s^2`$. The last two expressions have maxima $`25/363`$ and $`1/16`$, both strictly below $`2/27`$. The first has a unique maximum $`2/27`$ at $`z=1/3`$. Thus $`z\to1/3`$ uniformly. In this range the coefficients $`-z/(2k_i)+s g_i`$ are bounded away from zero on the negative side, where $`g_i`$ is $`0,g,1/27`$ for the three block sizes. Comparison with the lower bound gives $`\sum x_i^2=O(1/D)`$.

In particular all positive tree blocks now have $`z/x_i\ge3/4`$. Take maximizing internal weights in each block. At fixed proportions the part of the objective varying with the block masses at fixed $`z`$ is

```math
\sum_i\left(-z\tau_i x_i^2/2+\gamma_i x_i^3\right).
```

Here $`\tau_i`$ is the sum of squared proportions of the $`k_i`$ parts in the block, and $`\gamma_i`$ is the value of its internal polynomial at total one. Thus $`1/k_i\le\tau_i\le1`$ and $`0\le\gamma_i\le g_i`$. The derivative for each positive block is negative for large $`D`$, since all $`x_i=o(1)`$. An empty block would have zero derivative, so a transfer rules it out. All derivatives are equal, giving

```math
x_i(z\tau_i-3\gamma_i x_i)=\rho
```

for a common $`\rho>0`$. The factors in parentheses are bounded above and bounded away from zero. There are between $`D/3`$ and $`D`$ blocks. Hence $`x_i=\Theta(1/D)`$ uniformly.

Equalizing the $`k_i`$ part proportions could gain $`z x_i^2(\tau_i-1/k_i)/2`$ in the cone and lose at most $`g_i x_i^3`$ internally. Thus $`\tau_i=1/k_i+O(1/D)`$. Substitution gives $`x_i/k_i=\rho/z+O(D^{-2})`$. Summing with multiplicities $`k_i`$ proves (4).

### Overlap at fixed and consecutive sizes

By (4), every maximizing tree block has $`x_i\ge1/D`$ and every part in a maximizing triple block has mass at most $`2/D`$ for large $`D`$. For the latter assertion one may simply equalize the three weights, which optimizes both the cone and the product.

For fixed $`D,a`$, the attainable values of $`\lambda`$ contain the whole interval between the two extreme decisions. Indeed we can restrict to the common domain $`x_i\ge1/D,\ z/x_i\ge3/4`$ for tree blocks and then apply Section 3 with coefficients $`x_i^3`$. The interval width is at least $`b\delta/D^3`$, by using the all-continuing optimum as a test for the other extreme. Increasing $`a`$ by one adds one edge. The lower endpoint is nondecreasing and increases by at most $`8/D^3`$, by evaluating the previous graph at the new maximizing weights. Thus the intervals overlap.

For $`a=0`$ the lower endpoint is at most

```math
\frac{2}{27}(1-1/D)+O_b(D^{-3})
```

by (4), since only the $`b`$ tree blocks have internal contributions. At $`a=\lfloor(D-2b)/3\rfloor`$ the upper endpoint is at least

```math
\frac{2}{27}(1-1/D)+\frac{8}{27D^3}\left\lfloor\frac{D-2b}{3}\right\rfloor
=\frac{2}{27}(1-1/D)+\frac{8}{81D^2}+O_b(D^{-3}),
```

by equal part weights at $`z=1/3`$. Since $`8/81>2/27`$, this exceeds the lower endpoint at $`D+1`$ for large $`D`$. The lower endpoint at $`D`$ is also below the upper endpoint at $`D+1`$, by the same estimates. These intervals therefore cover a left neighborhood of $`2/27`$. Applying the interval criterion gives a left neighborhood of $`4/9`$ consisting of non-jumps. $`\square`$
