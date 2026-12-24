# The orientation spectrum of a unicyclic graph is an interval

A partial result for [issue #878](https://github.com/1337isnot1337/solved-conjectures/issues/878) and [Chandran et al., Conjecture 4.30](https://arxiv.org/html/2604.15909v1#S4). The [repository's forest argument](README.md) motivates the reorientation step. The long path and alternating arcs in the upper range adapt the cycle construction of Theorem 4.25 in the paper.

**Claim.** For every finite connected simple graph with exactly one cycle, the general position numbers of all orientations form an integer interval. This also gives every pseudoforest. General position numbers add over components because no path joins different components. Orientations can be chosen independently, and a sum of integer intervals is an interval. Apply the forest result to the tree components.

For an orientation $D$, write $g(D)$ for the largest size of a vertex set meeting each shortest directed path in at most two vertices. The union of all sources and sinks has this property, since none can occur internally. A shortest directed path on $m$ vertices gives $g(D)\le n-m+2$ in a graph of order $n$.

Let the cycle have $s$ vertices and let $b=n-s$. Pure cycles of length at least four are covered by Theorem 4.25. Check a pure triangle separately. Its cyclic orientation gives 2 and its transitive orientation gives 3. Henceforth $b>0$. View all attached trees as rooted on the cycle.

## Every value from the minimum through $b+1$

Fix the directions on the cycle from an orientation attaining the global minimum. Initially make all vertices off the cycle sources or sinks, alternating by depth, with every vertex at depth one a sink. The $b$ off-cycle vertices together with any one cycle vertex are in general position. Indeed a path between off-cycle vertices cannot use the cycle, since no arc leads into it from a tree. No off-cycle vertex is internal to any directed path.

Now process the off-cycle vertices in order of increasing depth. Force each to be a source or a sink so that its edge to its parent has the target direction. Subsequent steps preserve that edge. This reaches the chosen minimum.

Forcing one such vertex $v$ decreases $g$ by at most one. Every new geodesic between other vertices avoids $v$ and already existed as a path. Any strictly shorter old path must have used $v$. But distinct neighbours of $v$ are in different components after removing $v$, so endpoints connected by a simple path through $v$ have no path avoiding it. Thus each new geodesic between other vertices was an old geodesic. Removing $v$ from an old maximum set proves the bound. The sequence must visit every intervening integer.

## Every value from $b+2$ through at least $n-1$

Fix a cycle vertex $p$ with a neighbour $x$ off the cycle. Every prescription of directions for the edges from cycle vertices into their trees can be extended by making every off-cycle vertex a source or sink. Each child of a cycle vertex starts a separate tree.

**The value $b+2$.** Take a cyclic ordering $w,p,\ldots,z$. Direct the long path from $w$ through $p$ to $z$, with the extra arc $w\to z$. Keep $w$ a global source, $z$ a global sink and orient $x\to p$. All $b+2$ indicated sources and sinks give a lower bound. The path from $x$ through $p$ to $z$ is a geodesic on $s$ vertices, since the shortcut at $w$ cannot be reached. This gives the matching upper bound, also for $s=3$.

**Two adjacent values for each even $t$ with $4\le t\le s$.** Orient the cycle in $t$ successive runs of alternating direction. The first is a directed path from $p$ of length $s-t+1$. The remaining $t-1$ runs have length one. The first path is geodesic, since the complementary arc of the cycle has a change of direction. Keep all $t$ extrema of the cycle as global sources or sinks. The $b+t$ extrema and this geodesic give equality $g=b+t$.

Now reverse every edge of the branch attached via $x$, including its edge to $p$, so that $x\to p$, keeping the off-cycle vertices extreme. Only $p$ loses extremality. The geodesic extends backwards by one edge, giving $g=b+t-1$. Together these constructions reach $n$ for even $s$ and $n-1$ for odd $s$. In the latter case the only possible additional value is $n$. This completes the interval argument.

## Computational check

From the repository root run `python3 -I -B research/general-position-spectrum-interval/check_unicyclic.py`. Rooted trees are enumerated as unordered multisets of branches and cycle decorations up to rotations and reflections. For each graph the checker enumerates all orientations, computes directed distances by breadth-first search and tests vertex sets directly. It checks the spectrum and, when there are attachments, the individual reorientations and upper-range constructions.

The run covered 143 isomorphism types and 28,040 orientations on three through eight vertices. This is a finite regression for the written proof. The proof is informal and awaits independent review. The interval question for unrestricted graphs remains outside this result.
