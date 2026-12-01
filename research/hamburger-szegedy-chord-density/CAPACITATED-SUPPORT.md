# A path and cycle cover retaining all label incidences

**Partial reduction for Erdős #642, Erdős worker 22.** Let a finite simple bipartite graph have a label shore at least as large as its point shore, with every label of degree at least $d\ge3$. Some nonempty label set $S$ retains its full neighborhood and has a spanning union of cycles and paths in the induced graph on $S\cup N(S)$. Both ends of every path are points of degree one in the induced graph. Each label is adjacent to at most one point of degree at most two there. One can prescribe any single incidence of the induced graph to belong to the cover.

## The critical set and the flow

For a set $X$ of labels put
```math
F(X)=\sum_v \min(2,|N(v)\cap X|).
```
Choose $S$ inclusion-minimal nonempty with $F(S)\le 2|S|$. The entire label shore qualifies. A singleton has capacity at least three, so $s=|S|\ge2$. Every $l\in S$ satisfies $F(S-l)\ge 2s-1$. Deleting $l$ decreases the capacity by exactly its number of neighbors of degree one or two relative to $S$. Consequently that number is at most one. If $F(S)=2s-1$, all these decreases vanish. Every incident point then has degree at least three, making $F(S)$ even. This contradiction proves $F(S)=2s$.

Route two units from each label to its neighbors with unit capacity on incidences and two units of capacity at each point. For any set $X\subseteq S$ on the source side of a cut, optimizing the sides of the point vertices gives cut capacity $2(s-|X|)+F(X)$. Its minimum is $2s$. Integral max flow gives a cover with degree two at every label and degree $\min(2,|N(v)\cap S|)$ at every incident point, since the latter capacities after truncation sum to $2s$.

To prescribe an edge $lv$, route its first unit directly, remove that edge, reduce the remaining demand at $l$ to one and the point capacity at $v$ to one. For $X$ containing $l$, the effective capacity at $v$ and the demand each drop by one. For $X$ excluding $l$, capacity decreases by at most one, and every nonempty such $X$ had at least one unit of slack. The same cut test supplies the remaining flow. Conversely any single edge incident with a point of degree at least three can be excluded: its removal preserves $F(S)$ and reduces each proper-set capacity by at most one.

## Removing the private points

Write $c$ for the number of private points (those with one neighbor in $S$) and $b$ for the number of other incident points. Then $2b+c=2s$, so $c$ is even, $c\le s$, and $b=s-c/2$. The cover contains precisely $c/2$ paths with both ends private. Each has at least two labels since no label meets two private points. If $c=0$, the whole induced graph has a spanning 2-factor, and all label degrees are still at least $d$.

Delete the private points. From each former path delete any one of its labels. After deletion the path splits into two pieces, each with equally many labels and points and a perfect matching obtained by pairing consecutive vertices (either piece may be empty). The cycle components have perfect matchings as well. This gives balanced induced subgraphs of shore size $b\ge s/2$ with perfect matchings and minimum label degree at least $d-1$. Choices on different paths are independent, giving at least $2^{c/2}$ different surviving label sets. A matching alone does not close the remaining paths.

For an admissible host, let $q$ be the number of components in any cover obtained before deleting private points. Open each cycle into a path. Write $n'=s+b+c=2s+c/2\le5s/2$. The [single-path estimate](TRACEABLE.md) and the [two-path estimate](TWO-PATHS.md) give
```math
ds\le e(G[S\cup N(S)])\le 6qn'+5\binom q2.
```
Indeed each vertex is counted $q-1$ times in the size terms for pairs of paths. Every component uses at least two labels, giving $q\le s/2$. Hence $ds\le (65/4)qs$ and $q\ge4d/65$. Thus every such cover must fragment as $d$ grows. The flow does not bound $q$ from above or join these components into one cycle.

The cut condition here counts a singly hit point once. The double Hall hypothesis of Barát, Grzesik, Jung, Nagy and Pálvölgyi uses only points hit at least twice and asks for their number to be at least $|X|$ for each $|X|\ge2$. Their covering theorem does not transfer directly: in a linear incidence family two labels can have at most one common point. [Double Hall paper](https://arxiv.org/abs/2310.02909) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
