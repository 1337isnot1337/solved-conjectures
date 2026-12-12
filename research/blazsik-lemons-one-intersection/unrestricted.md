# Repairing a color along the graph of pairs

Consider a finite hypergraph $H$ on $V$ with edges of size at least two covered by $k$ types. No two edges of one type meet in exactly one point. As in [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5), proper means no monochromatic edge. Write $G$ for the graph of the two-element edges, including isolated vertices. All statements below work for $k\ge 2$ of either parity. Neither saturation nor circuit elimination is needed.

## Repair lemma

Start with an arbitrary assignment of $k$ colors. Let $A$ be one color class, of color $a$. Suppose some independent set $T$ satisfies
```math
|T\cap B|\ge |A\cap B|
\quad\text{for every connected component }B\text{ of }G.
```
Then one can make color $a$ proper without creating any new monochromatic edge in any other color. This holds at every step, even if the other colors have defects initially. Each step is either a change of one vertex from $a$ to a different color, or a swap along an edge of $G$ involving color $a$.

**Proof.** For each component route one unit from each member of $A$ to distinct members of $T$ in that component. Allow paths of length zero. Among all such routings choose one with minimum total length $d$. Equivalently, use a minimum size directed multiset of arcs along pairs with outdegree minus indegree given by the indicator of $A$ minus the indicator of a set $T'$ contained in $T$, with equal numbers from $T'$ and $A$ per component. The equivalence follows by removing directed cycles, splitting the remaining flow into source-to-sink paths and accounting for common vertices with paths of length zero.

If an edge $E$ is entirely in $A$, take $x\in E\setminus T$. It has net supply one. Follow a directed path from $x$ to a net sink and take its first arc $uv$ leaving $A$. Some edge in $A$ contains $u$. For $u=x$ use $E$, and otherwise use the preceding pair on the path.

If $u$ can change to any other color without making a new monochromatic edge of that color, make the change. The quotas remain satisfied and $|A|$ decreases.

Otherwise every other color is blocked at $u$ by an edge through $u$ whose remaining vertices all have that color. Include the edge in $A$ through $u$ as a blocker of $a$. Blockers of different colors meet exactly in $u$, so the $k$ colors have disjoint nonempty sets of blocking types. Each set consists of one type. In particular the color $j$ at $v$ is blocked by the pair $uv$, and all its blockers contain $v$ because they have the type of that pair.

Swap the colors of $u,v$. No new edge can have color $j$ throughout, since it would have been a blocker at $u$ avoiding $v$. Only color $a$ can gain a defect. Deleting one copy of the arc $uv$ gives a feasible flow for the new class of $a$ with the same $T'$, so $d$ strictly decreases.

Recompute the routing after each step. The pair $(|A|,d)$ decreases lexicographically, proving termination.

## An exact test by partial coverage

With $k$ as above, $H$ is $k$-colorable if and only if there are a set $U$ properly colorable with $k-1$ colors and an independent set $T$ such that
```math
|U\cap B|+|T\cap B|\ge |B|
\quad\text{for every component }B\text{ of }G.
```
The two sets may overlap. Necessity follows by separating one color of a proper coloring. For sufficiency give $V\setminus U$ the last color and apply the lemma.

In particular, write $\alpha_d$ for the maximum size of a set properly colorable with $d$ colors, and $\alpha=\alpha_1$. If $G$ is connected this test becomes
```math
\alpha_{k-1}+\alpha\ge |V|.
```
The full coverage question can thus be tested by two independent maximizations. The proof does not require their optimizers to fit together.

## Consequences for a single hole

Suppose $H$ is uncolorable in $k$ colors and has a proper partial coloring omitting just $x$. For any class $C$ of this coloring, there is no independent set $T$ satisfying
```math
|T\cap B|\ge |C\cap B|+\mathbf 1_{x\in B}
\quad\text{for all components }B.
```
Indeed, putting $x$ in $C$ would meet the hypothesis of the repair lemma. As a special case, the profile of one color cannot dominate that of another everywhere and strictly at the hole component.

If $G$ is connected then every class has size $\alpha$, since a smaller class would admit the repair. Consequently
```math
|V|=k\alpha+1,\qquad \alpha_d=d\alpha\quad (1\le d\lt k).
```
The upper bound is immediate by splitting a partial coloring into independent sets, and the partial coloring with hole $x$ attains all the bounds. For instance a connected pair graph of even order rules out a one-hole obstruction for even $k$. For odd $k$ the one-factorization of the complete graph on $k+1$ vertices realizes the obstruction with $\alpha=1$.

The [matroid case](balance.md) proves the numerical conclusions without connectivity under a circuit hypothesis. The [block swap proof](README.md) uses a single type together with arbitrary prescribed blocks. Here the other types are unrestricted and transporting a color between positions sometimes requires changing a class size. Treating several colors in sequence would need a proof that the unused quotas survive these changes. The lemma by itself supplies no such guarantee. It leaves the unrestricted [even case](https://github.com/1337isnot1337/solved-conjectures/issues/842) open.

Written proof with author checks only. No independent review or formal verification.
