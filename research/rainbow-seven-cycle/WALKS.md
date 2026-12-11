# The sharp density curve for seven-cycles

This answers Question 1 of [Plasma AI, *The seven-cycle case of the maximal anti-Ramsey conjecture*, Section 8](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=11), denoted by [P]. We prove the lower bound by constructing a single family of edges lying pairwise on common seven-cycles. The five-clique construction of [P, Theorem 1.3] gives the matching upper bound.

For an edge count $`e`$, write $`M(n,e)`$ for the minimum, over simple graphs with $`n`$ vertices and $`e`$ edges, of the largest number of edges lying pairwise on common seven-cycles. Write $`\chi_S(n,e,C_7)`$ for the least number of colors in any coloring of any such graph making every seven-cycle rainbow. We always have $`M(n,e)\le\chi_S(n,e,C_7)`$.

**Theorem.** If $`1/4\lt q\lt1/2`$ is fixed and $`s\in(0,1/2)`$ is determined by $`q=1/2-3s^2+4s^3`$, then for $`e=\lfloor qn^2\rfloor`$,

```math
M(n,e)=(q-s^3)n^2+o(n^2),\qquad
\chi_S(n,e,C_7)=(q-s^3)n^2+o(n^2).
```

The proof first bounds the loss when choosing a compatible family across a cut. To make the bound sharp we allow the inside of the cut to grow. If the estimate fails, a scaling argument produces a larger inside set on which it still fails. This iteration terminates in finitely many steps.

## 1. A defect term in the joint-clique inequality

Use the definitions of [P, Section 2]. In a finite simple graph a **joint clique** is a vertex set in which every pair, including a vertex paired with itself, admits walks of lengths both two and three. Internal vertices of the walks need not lie in the set. Take nonnegative vertex weights $`w_i`$, total weight $`W`$, and total edge weight $`Q=\sum_{ij\in E}w_iw_j`$. Write $`w(X)=\sum_{i\in X}w_i`$. Suppose every joint clique has weight at most $`m>0`$. Theorem 2.1 of [P] gives

```math
Q\le \frac{m^2+(W-m)^2}{2}.
```

In particular if $`Q>W^2/4`$, there is a joint clique of mass at least $`W/2+\sqrt{Q-W^2/4}`$, by first testing the cap $`W/2`$ and then the actual maximum.

Let $`u=W-m\ge0`$. Call two disjoint vertex sets anticomplete if no edge joins them.

**Lemma.** For disjoint vertex sets $`X,Y`$ with no edge joining them, and $`u\ge0`$,

```math
Q+(w(X)-u)_+(w(Y)-u)_+\ \le\ \frac{m^2+u^2}{2}.
```

Here $`a_+=\max(a,0)`$. This sharpens Theorem 2.1 of the source in the presence of a large separated pair. The proof modifies its optimization argument.

**Proof.** Fix $`m,X,Y`$ and optimize the difference of the two sides subject to nonnegative weights, $`W\ge m`$, and the joint-clique constraints. The difference tends to minus infinity as the weight norm diverges. Indeed the extra product is at most $`m^2`$, and $`Q\le(W^2-\sum_i w_i^2)/2`$. Suppose a positive maximum exists. Write $`a=w(X)-u,\ b=w(Y)-u`$ there. Both are positive by [Plasma AI, Theorem 2.1](https://github.com/plasma-ai/erdos-809/blob/eb385a88c1c98f88cafcc7d833abfb86d63b8bfc/paper/c7_threshold.pdf#page=3). At $`W=m`$ the absent cross edges alone contribute $`w(X)w(Y)`$ to the deficit from $`W^2/2`$. Hence $`W>m`$. Also $`a+b\le m-u`$, so $`m>u`$.

For $`d_i`$ the weighted degree, the gradient of the difference has entries

```math
g_i=d_i-u-a-b+b\mathbf1_{i\in X}+a\mathbf1_{i\in Y}.
```

Decreasing a positive coordinate is feasible locally, so $`g_i\ge0`$ and in particular $`d_i\ge u`$ on the support. Consequently $`d_i\le m`$ everywhere. Otherwise every positive-weight neighbor of a vertex of degree above $`m`$ would have a common neighbor with that vertex since the two degrees sum to more than $`W`$. Those positive-weight neighbors form a joint clique via the vertex and its incident triangles, a contradiction.

On $`X`$, $`d_i\le W-w(Y)=m-b`$. On $`Y`$, $`d_i\le m-a`$. Thus $`g_i\le m-u-a-b`$ everywhere. The normal cone of the feasible polyhedron expresses the gradient as a nonnegative linear combination of indicators of tight joint cliques, minus a vector supported on zero coordinates. Write $`L`$ for the sum of the clique multipliers. Taking a scalar product with $`w`$ gives

```math
mL=2Q-uW+2ab-m(a+b)>m(m-u-a-b).
```

The tight joint cliques of positive multiplier have common intersection of weight at least $`2m-W=m-u>0`$ by the weighted Hajnal lemma [Plasma AI, Lemma 2.2]. At a positive coordinate of this intersection the gradient equals $`L`$, a contradiction.

## 2. The cut problem with a growing core

Keep the same graph, with the walks and joint cliques always computed in the **whole graph**, even when some weights are set to zero. Fix a maximum joint clique $`K`$ of mass $`m>0`$. The core $`B`$ is any set containing $`K`$. Let $`F`$ be its complement. Put

```math
w(B)=m+f,\qquad w(F)=u,\qquad
h=\frac{m^2+f^2}{2}-Q_B,\qquad b=\frac{u^2}{2}-Q_F.
```

Here $`Q_A`$ denotes the total weight of edges internal to $`A`$. Thus $`b`$ includes the diagonal contribution $`\sum_{i\in F}w_i^2/2`$. The total defect is

```math
D=\frac{m^2+(f+u)^2}{2}-Q=h-G+b,\qquad
G=\sum_{i\in F}w_i(d_B(i)-f),
```

where $`d_B(i)=w(N(i)\cap B)`$. Both $`D`$ and $`h`$ are nonnegative by the joint-clique theorem of [P]. For $`h`$ set the weights on $`F`$ to zero. The quantity $`G`$ is signed.

On $`F`$ join distinct vertices in $`\Gamma`$ if there is a walk of length two or three between them. Put

```math
g_i=(d_B(i)-f)_+,\qquad p_i=w_i g_i.
```

Let $`R`$ be the **least loss of a clique** in $`\Gamma`$, where the loss is the total demand $`p_i`$ of the vertices it omits. The empty clique is allowed. For $`B=K`$, the demands are just the weights of the cut edges grouped by their outside endpoints. A clique therefore chooses which outside endpoints to keep. The role of the subtraction of $`f`$ in later stages will become clear in Section 2.2.

**Core inequality.** With this notation,

```math
R-b\le\frac u2\sqrt D.
```

### 2.1. Choosing a clique with exponential clocks

We first show

```math
R\le\sqrt h\,\min\{u/2,\sqrt b\}.
```

Ignore vertices of zero demand. For each remaining $`i`$ let $`X_i=N(i)\cap B`$, of mass $`f+g_i`$. Its competitors are the other positive-demand vertices nonadjacent to it in $`\Gamma`$. Let $`Y_i`$ be the union of their sets $`X_j`$. Then $`X_i,Y_i`$ are disjoint and anticomplete. A common vertex would give a two-walk, and an edge between them would give a three-walk. The lemma of Section 1 applied with the weights outside the core set to zero gives

```math
g_i(w(Y_i)-f)_+\le h,\qquad
w(Y_i)\le f+h/g_i,\qquad
g_j\le h/g_i\quad\text{for every competitor }j.
```

The use of the **union** is important. There can be many competitors.

If $`h=0`$, no positive-demand vertex has a competitor and $`R=0`$. Assume $`h>0`$. Choose positive numbers $`t_i`$ satisfying $`t_i t_j\ge h/4`$ on every competing pair. We claim

```math
R\le\sum_{i\in F} w_i t_i.
```

Give the vertices $`v`$ of the core independent exponential waiting times $`Z_v`$ of rates $`w_v`$, with zero rates interpreted as infinite waiting times. The minimum on a set of positive mass has rate its mass, by multiplying survival probabilities. Write $`Z(A)=\min_{v\in A}Z_v`$ and give each positive-demand vertex the score

```math
T_i=t_i\frac{f+g_i}{g_i} Z(X_i).
```

Keep $`i`$ if its score is strictly below every competitor's score. The retained set is a clique of $`\Gamma`$. We only need marginal loss bounds.

The score $`T_i`$ has rate $`g_i/t_i`$. If there are competitors, each satisfies

```math
T_j\ge \frac{h}{4t_i}\left(1+\frac{fg_i}{h}\right) Z(Y_i).
```

This common lower bound is independent of $`T_i`$ because $`X_i,Y_i`$ are disjoint. Its rate is at most

```math
\frac{4t_i(f+h/g_i)}{h+fg_i}=\frac{4t_i}{g_i}.
```

For two independent exponentials of positive rates, the probability that the first rings earlier is its rate divided by the sum of rates, by integration. Thus

```math
\Pr(i\text{ omitted})\le
\frac{4t_i/g_i}{g_i/t_i+4t_i/g_i}
=\frac{4t_i^2}{g_i^2+4t_i^2}.
```

This also holds with no competitors. Multiplying by $`g_i`$ gives at most $`t_i`$ by $`(g_i-2t_i)^2\ge0`$. The expected loss proves the claim.

Constant prices $`\sqrt h/2`$ give the first bound on $`R`$. If $`b\lt u^2/4`$, then $`Q_F>u^2/4`$. The joint-clique theorem of [P] in the induced graph on $`F`$ gives a clique of $`\Gamma`$ of mass $`pu`$ with $`p\ge1/2`$ and $`u^2p(1-p)\le b`$. If $`p=1`$, the loss is zero. Otherwise take prices $`(\sqrt h/2)\sqrt{(1-p)/p}`$ on the clique and $`(\sqrt h/2)\sqrt{p/(1-p)}`$ elsewhere. A competing pair meets the clique at most once, so these prices work. Their weighted sum is $`u\sqrt{hp(1-p)}\le\sqrt{hb}`$, proving the second bound.

### 2.2. Absorbing a tight joint clique

Call a joint clique of weight $`m`$ tight. Suppose a tight clique $`L`$ meets $`F`$ in a set $`X`$ of positive weight. Move all of $`X`$ into the core, keeping the weights fixed. Use primes for the new quantities. Then $`D'=D`$, $`u'=u-w(X)`$ and

```math
R'-b'\ge R-b .
```

Indeed, $`X`$ is a clique of $`\Gamma`$. If $`j\in F\setminus X`$ is nonadjacent in $`\Gamma`$ to some $`i\in X`$, then $`j`$ has no neighbor in $`L`$. A two-walk from $`i`$ to that neighbor followed by the edge to $`j`$ would give a three-walk. Thus all neighbors of $`j`$ in the enlarged core lie outside $`L`$ and have mass at most $`f'=f+w(X)`$. So $`g'_j=0`$.

Choose an optimal new clique and drop all vertices of zero new demand. We can add all of $`X`$ to it to obtain a clique for the old problem. For every remaining $`j`$,

```math
0\le g_j-g'_j\le w(X)-d_X(j).
```

It follows that

```math
R-R'\le\sum_{j\in F\setminus X}w_j(g_j-g'_j)
\le\sum_{j\in F\setminus X}w_j(w(X)-d_X(j))
\le b-b'.
```

The last inequality counts missing weight between $`X`$ and the remaining vertices. Hence any strict violation of the core inequality survives this operation.

### 2.3. Forcing a tight joint clique by scaling

Suppose there is a strict violation. Then $`u>0`$, $`b>0`$ and $`R>b`$. Holding the core weights fixed, multiply all weights in $`F`$ by a common factor $`t\ge1`$. Until the first time a joint clique meeting the positive-weight part of $`F`$ becomes tight, the maximum joint-clique weight remains $`m`$. If such a clique is already tight, apply Section 2.2 immediately.

Under the scaling, $`u,b,R,G`$ become $`tu,t^2b,tR,tG`$, respectively. The defect becomes $`h-tG+t^2b`$. Consider

```math
P(t)=h-tG+t^2b-\frac{4(R-tb)^2}{u^2}.
```

For $`1\le t\lt R/b`$ while the joint-clique cap holds, the strict violation is equivalent to $`P(t)\lt0`$. In particular $`P(1)\lt0`$. We show that $`P(t)\lt0`$ throughout $`[1,R/b]`$ as an algebraic statement.

- If $`b\ge u^2/4`$, the quadratic is concave and $`P(0)=h-4R^2/u^2\ge0`$ by Section 2.1. Its slope after 1 is negative.
- If $`b\lt u^2/4`$, the quadratic is convex. Using $`h\ge R^2/b`$ from Section 2.1 and $`P(1)\lt0`$ gives

```math
G>h+b-\frac{4(R-b)^2}{u^2}
\ge 2R+(R-b)^2\left(\frac1b-\frac4{u^2}\right)
\ge2R.
```

In this second case $`P'(R/b)=2R-G\lt0`$, so the polynomial is decreasing on the interval.

At $`t=R/b`$ the squared term vanishes. If the cap still held there, the negative value of $`P`$ would contradict the joint-clique theorem of [P]. Thus some clique reaches the cap strictly before then. Take the first such time, which exists since there are finitely many cliques and their weights are affine in $`t`$. The strict violation still holds then. Absorb the newly tight clique by Section 2.2.

Every absorption decreases the number of positive-weight vertices outside the core. A strict violation cannot persist to an empty positive-weight remainder. This contradiction proves the core inequality.

## 3. From a clique to a family of edges

**Weighted walk theorem.** Suppose $`W=1`$ and $`Q>1/4`$. Write $`m`$ for the largest joint-clique mass and $`u=1-m`$. Some family of edges in which every two distinct edges lie on a common closed seven-walk has weight at least $`Q-T`$, where

```math
D=1/2-Q-u+u^2,\qquad T=\frac u2(u+\sqrt D).
```

**Proof.** Choose a maximum joint clique $`K`$ and apply Section 2 with $`B=K`$, so $`f=0`$. Take all internal edges of $`K`$ and the cut edges whose outside ends belong to a minimum-loss clique of $`\Gamma`$. As in [P, Section 3], any two of the selected edges can be placed on a common closed seven-walk. Indeed it suffices to join corresponding ends by walks of lengths two and three.

- For internal edges both lengths are available.
- For one internal and one cut edge, use a two-walk between two inside ends. Join the others by a two-walk between vertices of $`K`$ followed by the cut edge.
- For two cut edges, take the available length between their outside ends and the other length between their inside ends. If the outside ends coincide, use a two-step return there.

Walks can repeat edges. The total weight omitted is

```math
Q_F+R=u^2/2-b+R\le T.
```

This proves the weighted walk theorem.

By Section 1, $`u\le1/2-\sqrt{Q-1/4}`$, and $`0\le\sqrt D\le1/2-u`$. Thus

```math
T\le\frac u4\le\frac18-\frac14\sqrt{Q-1/4}.
```

This estimate suffices for [the exact threshold](PROOF.md). To obtain the sharp coefficient put $`\delta=1/2-Q`$. If $`u>0`$, algebra and AM–GM give

```math
\delta+4T=u+\frac{4T^2}{u^2}
=\frac u2+\frac u2+\frac{4T^2}{u^2}\ge3T^{2/3}.
```

The inequality $`\delta\ge3T^{2/3}-4T`$ also holds at $`u=0`$. The function $`a\mapsto3a^{2/3}-4a`$ is strictly increasing and continuous on $`[0,1/8]`$, with endpoint values zero and $`1/4`$. This determines the required upper bound on $`T`$ uniquely.

## 4. Simple cycles and the matching construction

Take any $`n`$-vertex graph with $`\lfloor qn^2\rfloor`$ edges. By the [spectral cleaning argument](CLEANING.md) for [P, Lemma 4.1], delete $`o(n^2)`$ edges so that two distinct edges on a common closed seven-walk in the remaining graph belong to a common simple seven-cycle of the original graph. A diagonal choice of the lemma's deletion parameter suffices. Give each vertex weight $`1/n`$. The remaining total edge weight is $`Q=q+o(1)>1/4`$ for large $`n`$.

Now $`\delta=3s^2-4s^3+o(1)`$, so inversion in Section 3 gives $`T\le s^3+o(1)`$. Each edge has weight $`1/n^2`$. The selected family therefore proves

```math
M(n,\lfloor qn^2\rfloor)\ge(q-s^3-o(1))n^2 .
```

For the upper bound use [P, Theorem 1.3]. Its construction takes a chain of five cliques with proportions $`s^2,s(1-s),1-2s,s(1-s),s^2`$ and complete joins only between consecutive cliques. One common palette on the two end joins saves $`s^3(1-s)n^2+O(n)`$ colors. Each end clique shares colors with distinct edges internal to the opposite inner flank, saving another $`s^4n^2+O(n)`$ in total. All other colors are fresh. For every pair with the same color the two connecting paths in a cycle have total length at least six by the layer distances, so no seven-cycle contains both. The edge density is $`1/2-3s^2+4s^3`$. The derivative $`-6s(1-2s)`$ is strictly negative in the open range. Thus decreasing $`s`$ by a sufficiently large constant times $`1/n`$ before symmetric rounding ensures at least the requested number of edges. Deleting the $`O(n)`$ excess preserves admissibility. This gives the matching coefficient.
