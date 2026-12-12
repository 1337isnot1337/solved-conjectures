# Separating the links of a Pasch-free triple system

This is a partial result for [Problem 8/C, p. 473](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49), tracked in [#1052](https://github.com/1337isnot1337/solved-conjectures/issues/1052). The question asks whether it is consistent that every triple system on $`\omega_1`$ has an uncountable independent set or contains a Pasch. Its four triples are $ABC,CDE,AEF,BDF$ on six distinct points. Extra triples are allowed. [Consistency of failure](CCC-AMALGAMATION.md) is already known here.

Write $`L_a`$ for the graph whose edges are the pairs $xy$ with $axy$ a triple, treating $a$ as an isolated vertex. All sets below are subsets of $`\omega_1`$. Say a graph **meets every uncountable subset** of $X$ if its restriction to $X$ has no uncountable independent set.

The [split lemma](#a-restriction-on-all-crossing-triples-in-zfc) below uses ZFC alone and controls all crossing triples on a thinning.

**Theorem.** Assume Martin's axiom for $`\aleph_1`$ dense sets. For a Pasch-free triple system $H$, the following statements hold.

1. If $`L_a`$ meets every uncountable subset of $X$, then every other $`L_b`$ is countably chromatic on $X$. In fact the forcing of finite proper colorings for any finite union of these other graphs on $X$ is ccc, a conclusion in ZFC.
2. Either there is an uncountable $X$ such that every link of the induced system on $X$ is countably chromatic, or the following holds in **every** uncountable $X$. All but countably many $b\in X$ have $`L_b[X]`$ uncountably chromatic. There are disjoint uncountable $U,V\subseteq X$ and $a\in X\setminus(U\cup V)$ such that
   - for any uncountable $P\subseteq U$ and $Q\subseteq V$, some $p\in P$, $q\in Q$ satisfy $p\lt q$ and $apq\in H$,
   - for **every** $b\ne a$, even outside $X$, at least one of the following holds. The graph $`L_b[U]`$ has a countable vertex cover, or $`L_b[V]`$ is countably chromatic.

In the second case we can discard countably many vertices so that for each $v\in V$ the graph $`L_v[U]`$ has a countable vertex cover, and for each $u\in U$ the graph $`L_u[V]`$ is countably chromatic. In either case every uncountable set can be thinned to one on which each internal link has an uncountable independent subset inside every uncountable subset.

## A rectangle criterion

Say $G$ has the rectangle property on $X$ if any two uncountable subsets of $X$ can be thinned to disjoint uncountable sets with no $G$-edge between them. Finite unions preserve this property by successive thinning.

If $G$ has this property, order its finite proper partial colorings with colors in $\omega$ by extension. This poset is ccc. Indeed, from an uncountable family take a delta system of domains with common root coloring and fixed petal size. Enumerate each petal in increasing order. Divide the family into two uncountable groups. For each ordered pair of petal positions thin the two groups so that these positions across the groups have no edge between them. This is possible because petals are disjoint. Any two conditions from opposite final groups have a proper union. Under $`\mathrm{MA}_{\aleph_1}`$, meeting the dense sets that put each vertex in the domain gives a countable proper coloring. Density uses only the availability of a fresh color.

We will also use the contrapositive. Under $`\mathrm{MA}_{\aleph_1}`$, if $G[X]$ has uncountable chromatic number there are disjoint uncountable $U,V\subseteq X$ such that every uncountable subrectangle has an edge from a smaller point of $U$ to a larger point of $V$. Indeed the rectangle property fails. First separate the two sides into disjoint uncountable subsets. If one orientation can be avoided on an uncountable subrectangle, only the other orientation can witness the failure there. Swap the sides if necessary.

## Proof of the first assertion

For $a\ne b$ there is no alternating four-cycle in $`G=L_a`$, $`F=L_b`$. In fact two opposite $G$-edges and the other two $F$-edges give a Pasch by the [opposite matching criterion](POSITIVE-BARRIERS.md). The four vertices automatically avoid both $a$ and $b$.

Suppose $G$ meets every uncountable subset of $X$. In any uncountable $Y\subseteq X$, all but countably many points have uncountably many $G$-neighbors in $Y$. Otherwise one could choose an independent sequence of length $`\omega_1`$ among the points with only countably many such neighbors, excluding just countably many points at each step.

Take disjoint uncountable $P,Q\subseteq X$. If all but countably many points on each side have at most countably many $F$-neighbors across, remove the exceptions and choose uncountable anticomplete subsets recursively, again avoiding only countably many points at each step. Otherwise, after possibly swapping sides, choose $x\in P$ with both
```math
A=P\cap N_G(x),\qquad B=Q\cap N_F(x)
```
uncountable. Remove from $B$ the countably many points without a $G$-neighbor in $B$. For each remaining $y\in B$ choose such a neighbor $w$ in the original $B$. There is no $F$-edge from $y$ to any $t\in A$, since $xt,ty,yw,wx$ would alternate. The four vertices are distinct by disjointness and the absence of loops. Thus $F$ has the rectangle property. The criterion gives the first assertion.

## Proof of the second assertion

If no uncountable induced system has all links countably chromatic, for any uncountable $X$ the set of $b\in X$ with $`L_b[X]`$ countably chromatic must be countable. Otherwise that set itself would give such a system. Choose $a\in X$ with $`L_a[X]`$ uncountably chromatic. Use the contrapositive of the criterion to obtain $U,V$ as stated, dropping $a$.

Fix $b\ne a$ with $`L_b[V]`$ uncountably chromatic. Choose disjoint uncountable $`V_0,V_1\subseteq V`$ such that $`L_b`$ meets every uncountable subrectangle between them. For $i=0,1$, all but countably many $p\in U$ have uncountably many $`L_a`$-neighbors in $`V_i`$. Indeed, given uncountably many exceptions, each has countably many neighbors there, and we need to use the **direction** of the rectangle condition. For each exceptional $p$ choose a bound on those neighbors. Recursively select uncountable sequences of exceptions $`p_\xi`$ and points $`q_\xi\in V_i`$ with $`p_\xi\lt q_\xi\lt p_{\xi+1}`$ and $`q_\xi`$ beyond the bound for $`p_\xi`$. Choose each new $`p_\xi`$ above all earlier points. No forward edge between the selected sets is possible, a contradiction.

Outside the union of these two countable exceptional sets, $`L_b[U]`$ has no edge $pp'$. Otherwise there is a $q q'$ edge of $`L_b`$ between
```math
N_{L_a}(p)\cap V_0\quad\text{and}\quad N_{L_a}(p')\cap V_1,
```
and $p,q,q',p'$ form an alternating four-cycle. This proves the countable vertex-cover conclusion. Apply the co-countability assertion separately on $U$ and on $V$ to obtain the stated thinning.

Finally, inside any uncountable $X$, either no internal link meets every uncountable subset of any uncountable $Y\subseteq X$, or some $a$ and $Y$ witness this. In the latter case take $`Y\setminus\{a\}`$ and use the first assertion. A countably chromatic graph has an uncountable independent set on every uncountable subset.

## A restriction on all crossing triples in ZFC

Here is a stronger conclusion in the splitting case. A split of an uncountable set consists of disjoint uncountable subsets $U,V$ and an anchor $a$ outside their union such that for all uncountable $P\subseteq U$, $Q\subseteq V$ there are $p\in P$, $q\in Q$ with $p\lt q$ and $apq\in H$. We call this direction $U$ to $V$.

**Split lemma.** Let $H$ be Pasch-free with no uncountable independent set. In any split, one can thin both sides to uncountable subsets so that **every mixed triple** $x\lt y\lt z$ in the retained union satisfies
```math
y\in V,\qquad z\in U.
```
If the same sides have a split in the reverse direction as well, possibly at a different anchor, one can thus eliminate all mixed triples. Both conclusions are hereditary under further thinning of the retained sets.

**Proof.** Write $`E_{xy}`$ for the set of third points of triples through $x,y$, with $`E_{xx}`$ empty. For each uncountable $W$ put
```math
D_W(x)=\{y\in W:\lvert E_{xy}\cap W\rvert=\aleph_1\}.
```

We use three facts.

**Fact 1.** For all but countably many $x\in W$, the set $`D_W(x)`$ is uncountable. Otherwise, among the uncountably many exceptions choose an independent sequence of length $`\omega_1`$, keeping each pair $xy$ of chosen points light, meaning $`E_{xy}\cap W`$ is countable. At each step avoid the earlier points, their countable $`D_W`$ sets and the countable completions within $W$ of earlier pairs.

**Fact 2.** For $x\ne a$, at least one of $`D_U(x),D_V(x)`$ is countable. If both were uncountable, use the split to choose $`p\in D_U(x)`$ and $`q\in D_V(x)`$ with $apq\in H$. Use it again between $`E_{xp}\cap U`$ and $`E_{xq}\cap V`$, removing the four already named points first. The resulting $u,v$ give the Pasch $apq,auv,xpu,xqv$.

**Fact 3.** For each fixed $x\ne a$, the set
```math
B_x=\{u\in U:\lvert E_{xu}\cap V\rvert=\aleph_1\}
```
is countable. Suppose otherwise. For each $`u\in B_x`$ put $`W_u=E_{xu}\cap V`$. For any fixed uncountable $W\subseteq V$, all but countably many points in $U$ have uncountably many $`L_a`$-neighbors in $W$, by the increasing-sequence argument above. Recursively choose $`u_\xi\in B_x`$ and $`v_\xi\in W_{u_\xi}`$ for $`\xi\lt\omega_1`$ in strictly increasing interleaved order, all above $x,a$. At step $\xi$ require $`u_\xi`$ to have uncountably many $`L_a`$-neighbors in $`W_{u_\eta}`$ for every $\eta\lt\xi$. This excludes only countably many candidates. Now $`u_\eta v_\xi`$ cannot be an edge of $`L_a`$ for any $\eta\lt\xi$. Indeed choose $`w\in W_{u_\eta}`$ adjacent in $`L_a`$ to $`u_\xi`$, avoiding the other vertices. The four triples
```math
a u_\eta v_\xi,\qquad a u_\xi w,\qquad x u_\eta w,\qquad x u_\xi v_\xi
```
would form a Pasch. Take disjoint uncountable sets of indices for the two sequences. The interleaving ensures any forward edge would have $\eta\lt\xi$, contrary to the split.

Discard the exceptions from fact 1 on each side. Now for every retained $x$, the set $`D_W(x)`$ for the **opposite** side $W$ is countable by fact 2. We can select an increasing sequence of length $`\omega_1`$ retaining uncountably many points on both sides with the following exclusions. For every earlier $x$, avoid $`D_W(x)`$ for its opposite side and also avoid $`B_x`$. For each earlier pair $x\lt y$ and each side $S$, avoid $`E_{xy}\cap S`$ whenever this intersection is countable. All exclusions together are countable at any one step.

For a mixed triple $x\lt y\lt z$ the two upper points cannot be on the same side, by the exclusions for the opposite side of $x$. They cannot be respectively in $U,V$ by the exclusions using $`B_x`$ and the countable completions. This proves the lemma. A reverse split survives the first thinning, so the reverse conclusion follows by another application.

### A countable family of simultaneous restrictions

Thus in ZFC every Pasch-free system with no uncountable independent set satisfies the following alternative.

- Some uncountable induced system has the rectangle property for all its internal links.
- Or inside **every** uncountable set, for every nonempty countable linear order $I$, there are disjoint uncountable sets $`X_i`$ for $i\in I$ such that every triple $x\lt y\lt z$ in their union either lies in a single set or has the index of $y$ strictly greater than the index of $z$.

Indeed, if the first conclusion fails, every uncountable set has a split at an internal anchor by the orientation argument in the rectangle criterion. This implication needs no forcing axiom. Apply the split lemma recursively down a binary tree, assigning the retained $U$ to the left child and the retained $V$ to the right. Select a prefix-free family of finite binary words with lexicographic order $I$ and use the corresponding sets. To see that such words exist, enumerate $I$ and assign disjoint closed dyadic subintervals of $(0,1)$ in the required order, always leaving positive gaps between the finitely many intervals assigned so far and the endpoints. A dyadic interval here has length $2^{-n}$ and left endpoint a multiple of $2^{-n}$. The intervals give the words. At the first split separating a mixed triple, the middle point must go right and the last point left. In particular their indices are distinct and in decreasing order.

In the second case, for any countable ordinal $\alpha$ take $I=\alpha+1$. Choosing one increasing point from each of the first $\alpha$ sets gives an independent set of type $\alpha$ followed by an uncountable tail from the last set, with **no** triple using points from both. The tail can still contain triples. This argument reaches arbitrarily large countable types and does not construct a sequence of length $`\omega_1`$.

## Consequences and limits

The [forest example](../erdos-galvin-hajnal-sharp-triple-density/ASYMPTOTIC-DICHOTOMY.md) uses a coloring $g$ of pairs taking every natural number on every uncountable set and bijections $`u_z:D_z\to z`$ for $`D_z\subseteq\omega`$. It puts in $xyz$ for $x\lt y\lt z$ when $`g(y,z)\in D_z`$ and $`x=u_z(g(y,z))`$. For each fixed $x$ its link meets every uncountable subset of the tail. Indeed, on an uncountable subset of that set we can fix $n$ with $`u_z(n)=x`$, then find $y\lt z$ of color $n$. Thus under $`\mathrm{MA}_{\aleph_1}`$ the construction necessarily contains a Pasch, as does any construction with this property at two distinct anchors on a common uncountable set. This uses the joint link restriction even when all individual lower links are forests.

Here is a conditional obstruction to the two-graph argument without Martin's axiom. Suppose that a Suslin tree of size $`\aleph_1`$ has exactly two immediate successors at every node, with each strict descendant above one of them. Label these successors $0,1$. Let $`G_i`$ join a node to every strict descendant reached through its $i$-successor. Each $`G_i`$ meets every uncountable subset. From an independent set, taking the $i$-successor of each of its members gives an antichain of the same size. Yet no alternating four-cycle exists. A vertex of minimum height in such a cycle would have its two neighbors in opposite successor cones. A fourth vertex comparable with both would have to be the original vertex or a strict predecessor. Taking these two graphs as the only prescribed links on the tree, by adjoining two new anchors and placing each triple at its corresponding anchor, gives a Pasch-free system. Indeed a Pasch would need both anchors, each in two triples, giving the forbidden alternating cycle. The tree itself is independent in this example.

The independent subsets obtained link by link need not coincide. The missing step for 8/C is to handle all the different anchors on one uncountable subset. No proof of this step or of the opposite ZFC construction is claimed here.

Written argument, self-checked. No independent review or Lean verification.
