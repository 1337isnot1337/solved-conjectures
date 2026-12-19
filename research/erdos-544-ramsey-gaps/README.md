# Overlapping neighborhoods and one extra independent vertex

**12 December 2026.** The [four-cycle replacement](four/README.md) gives an unconditional gap of at least four for every integer $`k\ge4`$. The question of divergence remains open. The earlier overlap results follow below.

The [simultaneous path argument](contacts/README.md) gives a necessary condition for a short gap in terms of counts of maximal independent sets. In particular, if the gap is below six, every extremal graph has $`\Omega(k^2/\log^2 k)`$ maximum independent sets. A general estimate uses only the first $`b-1`$ size levels for a gap below $`3b`$. The counts needed to deduce divergence are unknown.

The [replacement bound and equality case](REPLACEMENT.md) show why the four-cycle arises and which restrictions on outside contacts can permit larger gains.

This is a partial result on [Erdős–Sós 544(i)](https://www.erdosproblems.com/544), tracked in [issue 1486](https://github.com/1337isnot1337/solved-conjectures/issues/1486). The limit is open. [Sources and scope](#sources-and-scope) distinguish the construction with separated neighborhoods from the overlap tests below.

Write $`n=R(3,k)-1`$ for $`k\ge 3`$, and $`K=k-1`$. A triangle-free graph $`G`$ of order $`n`$ with $`\alpha(G)\le K`$ exists by definition. In fact $`\alpha(G)=K`$, since otherwise adjoining an isolated vertex gives a contradiction. If we add $`s`$ vertices in a reconstruction with no triangle and independence number at most $`K+1`$, then
```math
R(3,k+1)-R(3,k)\ge s.
```

The main observation is an exact obstruction in terms of **maximal** independent sets. For fixed $`r`$ one only needs sets of size at least $`K+2-r`$. It is possible to test attachments with overlapping neighborhoods even when **every** pair of nonadjacent vertices has a common neighbor.

## A local constraint on extremal graphs

In the graph above every vertex $`x`$ belongs to a maximum independent set. Otherwise add a nonadjacent twin with neighborhood $`N(x)`$. A set containing both twins has size at most $`K`$ by the supposition, and all other sets project to $`G`$. This contradicts extremality.

Consequently $`\alpha(G-N[x])=K-1`$. For a nonisolated $`x`$ there is also an independent set of size $`K`$ avoiding $`x`$ and meeting $`N(x)`$, by taking a maximum set through any neighbor. An isolated vertex is impossible by the known gap of at least three applied at the preceding step (or by direct inspection when $`k=3`$). Thus neither of these two local bounds has slack at a single attachment vertex. This addresses the proposed slack test in [the daily working report](https://erdosproblemaday.com/report/544).

## An exact formula after deleting some incidences

For this section let $`G`$ be any triangle-free graph with $`\alpha(G)=K`$. Fix a nonempty independent set $`U`$ of size $`r`$, and put
```math
W=\{x\notin U:|N(x)\cap U|\ge 2\}.
```
For $`C\subseteq W`$ form $`G_C`$ by deleting the edges between $`C`$ and $`U`$. Write $`\mathcal M`$ for the inclusion-maximal independent sets of the **original** graph. Define
```math
b_I(C)=|\{u\in U\setminus I:N(u)\cap I\subseteq C\}|.
```

**Lemma.** Put $`N(D)=\bigcup_{u\in D}N(u)`$. Then
```math
\alpha(G_C)=\max_{\substack{I\in\mathcal M\\D\subseteq U\setminus I}}
  \bigl(|I|+|D|-|(N(D)\cap I)\setminus C|\bigr).
```

The set on the right is realized by removing the indicated neighbors from $`I`$ and adjoining $`D`$. Conversely, for any independent set $`J`$ in $`G_C`$, extend $`J\setminus U`$ to a maximal independent set $`I`$ of $`G`$. Take $`D=J\setminus I`$, a subset of $`U`$. The neighbors subtracted in the formula all belong to $`I\setminus J`$ because their edges to $`D`$ survive.

**Corollary for one-sided deletion.**
```math
\alpha(G_W)=\max_{I\in\mathcal M}\bigl(|I|+b_I(W)\bigr).
```
Indeed, outside $`W`$, no two vertices of $`U`$ share a neighbor. Each element of $`D`$ not counted by $`b_I(W)`$ therefore costs at least one distinct vertex of $`I`$. Taking precisely those counted attains the bound. The distinctness argument applies to $`W`$ itself. When only some shared incidences are deleted, one must allow several vertices of $`D`$ to cost a single neighbor.

## A one-sided enlargement

Replace each $`u\in U`$ by $`L_u,R_u`$ and add a vertex $`L_0`$. Keep all edges on $`V(G)\setminus U`$. Use the following remaining edges.

* $`L_u`$ sees all the old neighbors of $`u`$, and $`R_u`$ sees those outside $`W`$.
* Join $`L_u`$ to $`R_v`$ when $`u\ne v`$. Join $`L_0`$ to every $`R_v`$.

Each outside neighborhood is independent. The endpoints of a cross edge have no common outside neighbor, and the new vertices induce a bipartite graph. Thus the graph is triangle-free.

An independent set using only one side among the new vertices has maximum size $`K+1`$ on the left and $`\alpha(G_W)`$ on the right. A set meeting both sides can only use $`L_u,R_u`$ for a single $`u`$. It projects to an independent set in $`G`$ at a loss of one. The exact independence number is therefore
```math
\max\{K+1,\max_{I\in\mathcal M}(|I|+b_I(W))\}.
```

For an extremal $`G`$ the construction certifies a gap of at least $`r+1`$ precisely when
```math
b_I(W)\le K+1-|I|\qquad(I\in\mathcal M).
```
Here the equivalence concerns this graph passing the test. A failure gives no upper bound for the actual gap. When $`W`$ is empty one may add a symmetric $`R_0`$ joined to the entire left side for the already known gain of $`r+2`$.

## A counting consequence

Let $`r\ge2`$, let $`\lambda`$ be the largest number of common neighbors of two distinct vertices in $`G`$ and put
```math
M_r=|\{I\in\mathcal M:|I|\ge K+2-r\}|.
```
For an extremal $`G`$ as above, a sufficient condition for a gap of at least $`r+1`$ is
```math
\binom r2\frac{K+1}{n}
 + M_r\,r(r-1)\left((r-1)\frac{\lambda}{n}
             +(r-2)^2\frac{K^2}{n^2}\right)<1.
```

**Proof.** Take $`r`$ independent uniform samples of vertices, with replacement. Since each neighborhood is independent and hence has size at most $`K`$, the first term accounts for repetitions and adjacent pairs. In what follows count obstructions on tuples that are distinct and independent, without conditioning the sampling distribution.

Fix $`I\in\mathcal M`$, put $`p=K-|I|`$ and suppose the one-sided test fails for $`I`$. The set $`D`$ counted by $`b_I(W)`$ has size at least $`p+2`$. This already rules out $`|I|<K+2-r`$. Each $`x\in D`$ has a nonempty set $`A_x=N(x)\cap I`$ by maximality. Every member of $`A_x`$ sees a second sampled vertex. Moreover
```math
|N(D)\cap I|\ge |D|-p\ge 2
```
by removing these neighbors from $`I`$ and adding $`D`$ in the original graph.

There are two possibilities, each witnessed by two distinct sample positions $`x,y`$ in $`D`$. Fix a vertex order so all choices below are deterministic.

* All $`A_x`$ for $`x\in D`$ are equal. They contain at least two vertices. Given $`x`$, the vertex $`y`$ is adjacent to both of the first two, at probability cost at most $`\lambda/n`$.
* Some ordered pair has $`A_x\setminus A_y\ne\varnothing`$. Let $`b`$ be the first member of $`A_y`$ and let $`a`$ be the first member of $`A_x\setminus A_y`$. The second sampled neighbor of $`a`$ must be in one of the $`r-2`$ other positions. That of $`b`$ may be $`x`$ or an outside position.
  * If $`b`$ sees $`x`$, expose $`y`$ first. Hitting $`N(b)`$ with $`x`$ then costs at most $`K/n`$. Given both, hitting $`N(a)`$ at a prescribed outside position costs at most another $`K/n`$.
  * If the two hits use distinct outside positions, each costs at most $`K/n`$ given $`x,y`$. Together with the preceding case this gives $`(r-2)+(r-2)(r-3)=(r-2)^2`$ choices of positions.
  * If they use the same outside position, its vertex is adjacent to both $`a,b`$, at cost at most $`\lambda/n`$ for each of the $`r-2`$ positions.

Sum over the $`r(r-1)`$ ordered pairs and then the $`M_r`$ sets. The displayed strict inequality leaves positive probability of success.

In particular, on a subsequence with bounded gaps, take any fixed $`r\ge2`$ at least as large as that bound. Since $`n=\Theta(K^2/\log K)`$, every extremal graph on that subsequence must satisfy
```math
M_r=\Omega_r\!\left(\frac{n^2}{K^2+n\lambda}\right).
```
For example, at maximum codegree $`O(\log K)`$ this requires $`\Omega_r(K^2/\log^2 K)`$ near-maximum maximal sets. No argument here bounds their number from above in general.

## Two variants and a test case

**Splitting the shared vertices.** Partition $`W=C\sqcup C'`$. Use $`G_C`$ on the left and $`G_{C'}`$ on the right, identifying the outside vertices. Keep the cross edges with distinct labels. Add the apex of a side exactly when its deletion set is empty, joining that apex to all new vertices of the opposite side including the opposite apex if present. The gain is $`r`$ plus the number of apices. An outside vertex with at least two neighbors in $`U`$ attaches on only one side, so no cross edge can close a triangle. For $`F(B)=\alpha(G_B)+\mathbf 1_{B=\varnothing}`$, the exact independence number is
```math
\max\left\{F(C), F(C'), 2+\max_{I\in\mathcal M\,:\,I\cap U\ne\varnothing}|I\setminus U|\right\}.
```
For the mixed term both copies of the same vertex must be taken. Their combined outside neighborhood is its entire original neighborhood. The surviving outside set together with this vertex extends to some $`I`$ as in the formula. Conversely each such $`I`$ yields the displayed size by doubling **one** of its anchors and dropping all the others. Counting other anchors in the mixed term would already fail for $`K_{2,3}`$ with two anchors in its larger part and the two common neighbors in different parts of the split.

**Retaining both full neighborhoods.** Instead, keep both apices and all outside adjacencies on both sides. Keep a cross edge between ordinary copies exactly if the labels are distinct and their original neighborhoods are disjoint. This restores triangle-freeness. For any independent $`I`$ let
```math
T(I)=\{u\in I\cap U:N(u)\cap N(v)\ne\varnothing
   \text{ for every }v\in (I\cap U)\setminus\{u\}\}.
```
The independence number is
```math
\max\left\{K+1,\max_{I\text{ independent}}\bigl(|I|+|T(I)|\bigr)\right\}.
```
In a set avoiding the apices, project the labels back to obtain $`I`$. Any doubled label must belong to $`T(I)`$. Conversely use the left copy of each label of $`I`$ and the right copy of every member of $`T(I)`$. An apex allows exactly the original graph plus one. This variant gives a gap of at least four when two nonadjacent vertices occur in no common maximum independent set, even if they have a common neighbor. For two vertices with no common neighbor the gap of four is already in Zhu, Xu and Radziszowski.

**Examples.** The Petersen graph has diameter two and $`K=4`$. Use the three neighbors of a vertex as $`U`$. The center is the only shared neighbor because there is no four-cycle. Deleting its incidences costs at most one in independence number, so the one-sided construction gains four. The symmetric variant has independence number six since all three anchors can be doubled. This demonstrates a distinction between the constructions. The Petersen graph is not of extremal order for $`K=4`$.

On the eight-vertex circulant with steps $`\pm1,4`$ and the thirteen-vertex circulant with steps $`\pm1,\pm5`$, take $`U=N(0)`$. The split test fails for **every** partition of the shared vertices in both cases. Extending the argument to unbounded gains on extremal graphs would require control of the obstructing sets, a better choice of anchors, or a different construction.

[The checker](check.py) builds the graphs and computes independence numbers by enumerating maximal cliques of their complements. With Python 3.12 and NetworkX it checked all 65 nonempty unlabelled triangle-free graphs of order at most six, 1,253 nonempty independent anchor choices and 2,056 splits, plus the three larger examples.

## Sources and scope

* [Erdős, 1981, equation (9)](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3) asks for divergence of the consecutive gaps. Equation (10) in that scan uses a square root. The second question on the [modern problem page](https://www.erdosproblems.com/544) instead divides by $`k`$. Neither second assertion is used here.
* [Burr, Erdős, Faudree and Schelp](https://users.renyi.hu/~p_erdos/1989-21.pdf) give the pointwise lower bound three. [Zhu, Xu and Radziszowski, Construction 5 and Corollaries 6–7](https://arxiv.org/pdf/1507.01133) give four for non-bicritical extremal graphs and a comparison with a clique missing one edge. See also [Radziszowski, Small Ramsey Numbers, Section 2.3(e)](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=12).
* The construction with separated neighborhoods and two apices is taken from [Open Math Agents, part i, R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/62d8b7544649e3f637e1d869b1c4a46bed2f9795/proofs/Erdos544.erdos_544.parts.i.R2.H2.lean#L54-L88). I inspected the source, without rerunning Lean. The overlap formulas and counting argument above are written arguments, with no independent review.
* The [OpenAI ratio result](https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf) concerns relative growth. Even the [known order of growth for fixed first parameter three](https://arxiv.org/abs/2505.13371) permits short stretches of bounded gaps. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1486) records the bounded prior-resolution search and its limits.
