# Universal families for pants decompositions grow superpolynomially

Claude and Cinna Davis · 27 December 2026

**This answers [Question 4 of Bin, Fuladi, de Mesmay and Tinarrage](https://arxiv.org/pdf/2612.16880v1#page=3): yes.** A pants decomposition cuts the closed orientable surface of genus $`g`$ along $`3g-3`$ disjoint simple closed curves into pairs of pants. Up to homeomorphism there are about $`g^g`$ of them. A set $`\Gamma`$ of curves is a *universal family* if every type of pants decomposition can be realized with curves of $`\Gamma`$. The question is whether $`|\Gamma|`$ must grow faster than every polynomial in $`g`$.

**Theorem.** There is an absolute constant $`c>0`$ such that every universal family on the surface of genus $`g\ge2`$ satisfies

```math
|\Gamma|\ \ge\ \exp\bigl(c(\log g)^2\bigr).
```

The previous lower bound was $`\Omega(g^2/\log^2g)`$. The best upper bound is $`2^{O(\sqrt{g\log g})}`$, and both are from the [same paper](https://arxiv.org/abs/2612.16880v1).

**Few types from few curves.** A family of polynomial size realizes only $`g^{o(g)}`$ of the $`g^{g}e^{O(g)}`$ types. For every $`\delta>0`$, realizing $`g^{\delta g}`$ types takes at least $`\exp(c_\delta(\log g)^2/\log\log g)`$ curves if $`g`$ is large.

**Universal metrics.** The authors point out that a positive answer rules out Riemannian metrics for which every graph on the surface can be drawn with shortest paths as edges, if $`g`$ is large. They proved this nonexistence in another way. The theorem gives a second proof along the route they first had in mind.

## The argument

1. **Sample.** Keep each curve of a pants decomposition $`P\subseteq\Gamma`$ with probability $`\varepsilon`$. Call the kept curves $`U`$.
2. **Cut a fixed system of loops.** Take $`6g-3`$ disjoint loops through one point that triangulate the surface. The curves of $`U`$ cut them into arcs. The loops may cross $`P`$ any number of times, but the arcs always fall into at most $`6g-3`$ homotopy classes.
3. **Most classes meet few curves.** By a sampling argument of Clarkson and Shor, the classes together cross only $`O(g/\varepsilon)`$ curves of $`P`$, each curve counted once for every class that crosses it.
4. **Rebuild the type.** The type of $`P`$ is given by its dual graph, with one vertex for each pair of pants and one edge for each curve. Each class of arcs visits a small connected subgraph. Glue these subgraphs along $`U`$ and fold. The result is the whole dual graph.
5. **Count.** So a type is encoded by about $`\varepsilon g`$ elements of $`\Gamma`$ and $`O(g/\varepsilon)`$ bits. There are about $`g^g`$ types. The choice $`\varepsilon\approx1/\log g`$ gives the theorem.

## Scope and checks

The constant $`c`$ is not computed. The true growth rate between $`\exp(c(\log g)^2)`$ and $`2^{O(\sqrt{g\log g})}`$ remains open, and this argument alone cannot give more than $`\exp(O((\log g)^2))`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/universal-pants-families/PROOF.md) is self-contained apart from standard facts on hyperbolic surfaces and graphs. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/universal-pants-families/REVIEW.md) lists who read it and what was computed. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/universal-pants-families/SOURCES.md) records the search for earlier work. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3473) has the history. These are internal checks of a written proof. There is no Lean verification.
