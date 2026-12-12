# Deterministic repair with dense placement lists and arbitrary graph degrees

**Status:** Structural partial in the BEC grid-list model. Direct written audit only; no independent review, Lean verification, priority claim or unrestricted BEC resolution.

This extends the [mixed-factor matching algorithm](https://github.com/1337isnot1337/solved-conjectures/blob/0691ee956f787eab5d87d9a8927e54dc2ba17a82/research/bec-mixed-block-local-repair.md) to graphs that need not be matchings. It combines the classical [Sauer–Spencer degree-product switch](https://doi.org/10.1016/0095-8956(78)90006-0) with two-sided row and column allowances within an individual placement factor.

## A factor-local switch certificate

Fix a red graph on the cells and a legal assignment $f$ of all blue vertices to cells. A factor has blue sources $S$ and cells $T$, both of size $q$, with a specified bipartite allowed graph $A$ possessing a perfect matching. For a source $u$ in $S$ and its current cell $a=f(u)$, write $r(u)$ and $c(a)$ for their degrees in $A$. Define
```math
P_f(u)=\sum_{v\in N_B(u)} |N_R(f(v))\cap T|,
\qquad
Q_f(a)=\sum_{b\in N_R(a)} |N_B(f^{-1}(b))\cap S|.
```
If $u$ is incident with at least one collision and
```math
r(u)+c(a)\ge q+P_f(u)+Q_f(a)+1,
```
one legal swap within the factor strictly decreases the global collision count, including collisions across factor boundaries.

There are at least $r(u)+c(a)-q$ candidate partners $w$ in $S$ satisfying both allowed assignments $u\to f(w)$ and $w\to a$. Let $F$ be the set of partners whose old cells have a red edge to the current cell of some blue neighbor of $u$. Let $G$ be the partners with a blue neighbor currently at some red neighbor of $a$. The corresponding two-step walk counts are exactly $P_f(u)$ and $Q_f(a)$, respectively, since $f$ is a bijection. Let $m$ count all blue neighbors of $u$ that currently collide with it, including neighbors outside $S$. Each supplies one walk ending at $u$ in each count, so both sets contain $u$ with multiplicity at least $m$. In particular $|F\cup G|\le P_f(u)+Q_f(a)-2(m-1)-1$.

There are at most $m$ additional partners whose edge to $u$ is blue and would map to a red edge *after* the swap: any such partner already collided with $u$, since a swap leaves the unordered cell pair unchanged. Thus at most $P_f(u)+Q_f(a)+1-m\le P_f(u)+Q_f(a)$ partners are forbidden. For a partner outside this union, every blue edge touching exactly one swapped vertex is safe by the corresponding walk check, and the edge touching both, if present, is safe by the extra exclusion. The test excludes $w=u$. At least one collision is removed and none is added. This argument does not assume neighbors lie in the factor.

A uniform sufficient condition is $2\delta(A)-q\ge2\Delta_R\Delta_B+1$. More usefully, one can bound each term of $P_f$ by maximizing over the allowed cells of $v$, and each term of $Q_f$ over the blue sources allowed at $b$, retaining the intersections with $T$ and $S$. Then it suffices to check the resulting inequality for each allowed pair that can be incident with a collision. This is a polynomially checkable, placement-independent condition for a fixed red graph. To obtain a certificate uniform over legal red placements, use the graph of all *possible* red edges on cells in both counts, which is computable by enumerating candidate cells for each red edge. Overcounting incompatible pairs only weakens the certificate and cannot make a false pass.

## Mixed factors

Suppose every blue factor is either a singleton or a four-cycle in the allowed placement graph, or a larger factor with the uniform swap certificate above. Let $U$ be the cells of the small factors and $W$ their sources. The blue graph induced on $W$ and the red graph placed on $U$ are required to be matchings; outside those restrictions the graphs may have arbitrary degrees. For red list factors that are singleton edges or alternating cycles, a direct sufficient test for the red assumption is that the subgraph on all red vertices that can ever occupy a cell of $U$ is a matching.

Apply the [disjoint-transposition lemma](https://github.com/1337isnot1337/solved-conjectures/blob/ed99889783a35673cfe8700fff47aebeea372a5b/research/bec-four-cycle-matching-dichotomy.md) to $W$ and $U$. As before, fixed-image blue edges in those factors give a 2-SAT test on the red cycle bits. This test is necessary in the full instance, and any satisfying assignment extends to small factors because their induced inputs are matchings. Place the large factors via any perfect matchings of their allowed graphs. Every remaining collision has a large endpoint, and the factor-local certificate yields a move changing only a large factor and decreasing the global collision count. Stop at zero. There are at most as many moves as blue edges, each found by polynomial search. With no small factors, red placements can simply be fixed; the same certificate then covers arbitrary red and blue graphs.

The sharp threshold for two matchings remains stronger at even orders. This is a sufficient threshold for the higher-degree case, not a sharpness claim. The ordinary BEC hypothesis does not imply this certificate. Compare the one-bijection forbidden-pair framework of [Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488) and the distinct [two-sided probabilistic certificate](https://github.com/1337isnot1337/solved-conjectures/blob/e6e3b572dee6767f9c3cb841261ed17fc19229ea/research/bec-two-sided-switch-load.md). The latter bounds canonical event probabilities; this note instead obtains a deterministic descent rule and allows sparse four-cycle factors alongside dense ones. The bounded comparison does not establish priority.
