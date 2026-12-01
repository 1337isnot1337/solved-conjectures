# A degree-weighted cycle-merging criterion for irregular hosts

**Research draft for Erdős #642, Erdős worker 22.** The following extends the separator step in the [regular-host argument](LOGLOG-BOUND.md) to graphs with unrestricted maximum degree. It also gives a sufficient packing condition in terms of degree mass. The existence of the required packing in an arbitrary host is open.

Let $G$ be a finite simple graph of minimum degree $d\ge32$ and maximum degree $\Delta$. Give each vertex weight $w(v)=d_G(v)/\Delta$, and write $w(A)$ for the sum on a vertex set. There is an induced subgraph $H$ with the following properties, for an absolute integer $x_0$.

1. Its edge count is at least $(7/16)\Delta w(H)$.
2. If $H$ contains disjoint cycles covering at least $3w(H)/4$ together, with weight at least $x_0$ on each, then $G$ contains a cycle having at least as many chords as vertices.

The second assertion concerns a single family of genuine cycles. An ordinary cycle factor can have too little weight on individual cycles. The conclusion applies to the support of the output cycle with the degrees of the original host as weights.

## A separator bound for groups of terminals

Set $\alpha=1/8$ and $L=16$. Choose a nonempty induced $H$ maximizing
```math
\frac{e(H)+(\Delta/4)(w(H)^\alpha-L^\alpha)}{w(H)}.
```
All weights are positive and at most one. The whole graph has $w(G)=2e(G)/\Delta\ge d>L$, so the maximum is strictly greater than $\Delta/2$. Since $2e(H)\le\Delta w(H)$, the maximizer has $w(H)>L$. The same comparison gives
```math
e(H)>\Delta w(H)\big(1/2-w(H)^{\alpha-1}/4\big)\ge(7/16)\Delta w(H).
```
Subtracting $L^\alpha$ in the objective prevents tiny positive-weight sets from maximizing solely through the bonus.

Let $T_1,\ldots,T_m$ be disjoint terminal sets in $H$, each of weight at least $z$, with $m\ge2$. Suppose $Z$ meets every path between distinct terminal sets whose internal vertices avoid all of them. No component of $H-Z$ meets two sets, since a shortest connection between different sets would give such a path. Call a set good if it retains at least $z/2$ of its weight outside $Z$. There are at most $2|Z|/z$ other sets, by disjointness and the weight cap of one.

If there are $g\ge2$ good sets, group all components meeting each good set into a separate part. Put all unassigned components and $Z$ with a part of largest weight. The final part weights $u_1,\ldots,u_g$ then satisfy $u_1\ge u_j\ge z/2$ for $j\ge2$. Every crossing edge meets $Z$, so there are at most $\Delta |Z|$ of them. Summing the maximizing inequalities for these induced parts and using concavity gives
```math
4|Z|\ge\sum_j u_j^\alpha-w(H)^\alpha-(g-1)L^\alpha
\ge\sum_{j=2}^g\big((1-\alpha)u_j^\alpha-L^\alpha\big).
```
Indeed $w(H)^\alpha-u_1^\alpha\le\alpha u_1^{\alpha-1}\sum_{j\ge2}u_j\le\alpha\sum_{j\ge2}u_j^\alpha$. For $z$ above an absolute threshold this proves $|Z|\ge c z^\alpha(g-1)$ for an absolute $c>0$. Also $m-g\le2|Z|/z$. If $g\le1$, the latter bound alone estimates $m-1$. In all cases, adjusting the constant gives
```math
|Z|\ge c_1z^\alpha(m-1).
```

This is the terminal-transversal estimate used in the proof of Ma–Zhao Lemma 2.6. For completeness let $b=\lfloor c_1z^\alpha/2\rfloor$. Given a nonempty proper subset of $k$ terminal sets, combine the others into one set. The estimate and their Lemma 2.4 give a disjoint packing of at least $bk$ paths, with at least one endpoint per path in the specified subset. For the full family they give $b(m-1)$ paths and hence at least $bm$ endpoints. Their Lemma 2.5, the matroid selection step, now gives a *single* disjoint packing with at least $b$ endpoints on every terminal set. All paths have interiors outside the terminal sets. [Ma–Zhao, Lemmas 2.4–2.6](https://arxiv.org/html/2610.02053v1#S2)

## Checking the change from order to weight in cycle merging

We use the proof of Ma–Zhao Lemma 2.3 with additive vertex weight in place of the order of a cycle. Here are the details on which that change depends. Suppose at least two disjoint cycles each have weight at least an integer $z$. Put $s=\lceil z^{1/80}\rceil$. For $z$ sufficiently large the preceding packing supplies $s^8$ distinct endpoints per cycle, since $8/80<1/8$. Counts of endpoints, connector paths and auxiliary-graph edges in the proof still count objects. A cycle is short in this application if its *weight* is below $2z$. Write $M$ for the total input weight. For the duration of a step, weights outside the input cycles may be set to zero and restored afterward.

- In Claim 1 the probability that any input cycle is put in the auxiliary family is at most $2/s$. Linearity of expectation applies to its weight and to the term $2z$ per chosen cycle, since the number of cycles is at most $M/z$. This gives the same $6M/s$ budget.
- In all three choices of a complementary arc, the *interiors* of the candidate gaps are disjoint. Their total weight is bounded by that of the containing cycle. The endpoints are retained when the complementary arc is used. In Claim 2 the intervals containing the groups of $s$ endpoints are vertex-disjoint within each family. At least half have weight at most twice the average upper bound, including when the containing path has weight zero. The earliest-ending-interval selection depends only on the order, so the loss bounds in Claims 2 and 3 apply to weight.
- In equation (5) the selection probability of each central interval is $1/s$ and each exceptional leaf has probability at most $1/s$. For a star with $t$ leaves, $tz$ is at most the sum of their weights. Thus the same $5M_Q/s$ estimate holds with $M_Q$ the weight in the star. Complementary forests in the two auxiliary even-subgraph constructions bound the *number* of discarded leaf paths. Each discarded leaf was short and so costs less than $2z$ in weight.
- The final deletion within a star tests weight against $3z/2$. A cycle containing two preserved leaf paths has weight at least $2(1-2/s)z$. Every cycle deleted in the nonempty selected-interval case therefore uses one of the same bounded number of central path segments as in the original proof. Its deletion costs less than $3z/2$. With no selected interval, the single resulting cycle retains at least $(1-7/s)M_Q$ and $M_Q\ge2z$. Other long cycles kept intact retain their full weight.

These are the uses of length in the construction and its loss estimates. The endpoint orders, vertex-disjointness and parity operations are unchanged. The output family has minimum weight at least $3z/2$ and total weight at least $(1-13z^{-1/80})M$. [Ma–Zhao, proof of Lemma 2.3](https://arxiv.org/html/2610.02053v1#S2)

Iterate while at least two cycles remain, using $\lfloor3z/2\rfloor$ for the next integer threshold. For $z\ge6$ this increases the threshold by a factor of at least $4/3$. Since the total available weight is finite, the process ends at one cycle. Choose $x_0$ sufficiently large that the geometric sum of the fractional losses from $x_0$ onward is at most $1/16$. The final cycle $C$ has weight at least $(15/16)(3/4)w(H)=45w(H)/64$. If the initial family was a singleton the same bound holds directly.

Deleting omitted vertices from $H$ loses at most $\Delta(w(H)-w(C))$ edges. Hence the support of $C$ spans at least
```math
(7/16-19/64)\Delta w(H)=(9/64)\Delta w(H)\ge(9d/64)|V(H)|\ge2|C|.
```
This proves the criterion. The threshold $w(H)>16$ alone gives no lower bound of $x_0$ on the weight of a particular cycle. Finding a starting packing or treating the low-mass maximizers directly remains necessary.

## Why the packing condition needs a separate argument

Even the maximizer can fail the three-quarters packing condition. Take $G=K_{a,b}$ with $a\ge32$ and $b\ge4a$. An induced maximizing subgraph uses $xa$ vertices from the small shore and $yb$ from the large shore, with $0<x,y\le1$. Their vertex weights are respectively one and $a/b$. The first assertion of the criterion gives $xy/(x+y)\ge7/16$, forcing each of $x,y$ to be at least $7/9$. Every disjoint cycle family visits equal numbers on the two shores, at most $xa$ apiece. Thus its weight fraction is at most
```math
\frac{x(1+a/b)}{x+y}\le\frac{9}{16}(1+a/b)\le45/64<3/4.
```
The original graph has many witnesses, for instance a Hamilton cycle of $K_{4,4}$. The obstruction is specifically to forcing the required mass packing in this maximizer. It motivates changing the relative sizes of the shores or measuring the edges inside a candidate packing.

[Full conjecture](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
