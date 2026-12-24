# A component test for list edge coloring

Partial result for [#2233](https://github.com/1337isnot1337/solved-conjectures/issues/2233). The [offline handoff](HANDOFF.md#gap-checks-and-possible-next-step) asks how to use the outgoing intersections without charging the same arc twice. We give a sufficient condition that tests the **original** lists. The proof allows intersections larger than two.

Use the [ranking setup](OFFLINE.md#a-palette-test) on the edges of a finite loopless multigraph. In particular each incident pair has at least one arc between its members, opposite arcs are allowed and an ordered arc is counted only once. An arc is active if its lists intersect. Require that each nonempty list $S_e$ has size at least one plus the active outdegree of $e$. All lists must be finite and nonempty. An ordinary proper $k$-edge-coloring supplies suitable rankings for lists of size at least $k$ by the paired-class construction there.

Make a state $(e,c)$ for each list entry. For every arc $e\to f$ put in all transitions

```math
 (e,c)\longrightarrow(f,d)
 \quad\text{for distinct }c,d\in S_e\cap S_f.
```

**Test.** If no arc $e\to f$ and distinct shared colors $c,d$ have **all four** states $(e,c),(e,d),(f,c),(f,d)$ in one strongly connected component, a proper list edge coloring exists.

## Proof

Suppose the lists are uncolorable. With the arcs fixed, take a bad restriction to a subset of edges and nonempty sublists satisfying the same active outdegree budget, minimizing the sum of the list sizes. In this proof use $S_e$ for these restricted lists. Recall [properties 1 and 2](OFFLINE.md#what-must-survive-in-a-bad-assignment).

- Each list is tight, $|S_e|=1+d^+(e)\ge2$. Slack permits erasure. At outdegree zero, color the edge with its only color and remove it, deleting that color on its neighbors. Every losing neighbor had an outgoing arc to the removed edge, so the budget survives and the smaller instance would extend.
- For any nonempty collection of $r$ active outgoing arcs at $e$, their intersections with $S_e$ together contain at least $r+1$ colors. Otherwise erase that union at $e$. The list stays nonempty and at least $r$ arcs disappear, contradicting minimality. In particular every active arc shares at least two colors.

Take a sink strongly connected component in the restricted transition graph. Let $U_e$ be its colors at $e$, possibly empty. If an active outgoing arc $e\to f$ has an intersection meeting $U_e$ in a color $c$, every other color of that intersection belongs to $U_f$ by closure under transitions. Thus erasing all the $U_e$ simultaneously would deactivate this arc.

Suppose every $U_e$ is a proper subset of $S_e$. At $e$ the untouched outgoing arcs have intersections contained in $S_e\setminus U_e$. By the second property there are at most $|S_e\setminus U_e|-1$ such arcs, also valid when there are none. The simultaneous erasure therefore leaves every list nonempty and within budget. This counts each ordered arc once regardless of how many transitions it supplied. At least one color was erased, contradicting minimality.

Consequently some $U_e=S_e$. Choose any active outgoing arc from $e$ and two distinct shared colors $c,d$. Both states at $e$ are in the sink component. Their transitions put both states at $f$ there too. Every transition used in this argument persists on restoring edges and colors, so all four states were strongly connected in the original graph. This proves the test.

## A connected cubic example

Take four disjoint triangles with cyclic edge orders $(0,1,2),(3,4,5),(6,7,8),(9,10,11)$. Turn $e$ is the vertex between $e$ and its cyclic successor. Add links numbered 12 through 17 between the following pairs of turns in order.

```text
(1,3) (4,6) (7,9) (10,0) (2,8) (5,11)
```

At turn $e$ prefer the successor, then the link, then $e$. Every edge has two outgoing arcs. From the palette $`\{0,1,2,3\}`$ omit one color per edge in numerical edge order.

```text
2 1 3   3 0 2   1 0 3   0 1 2   2 3 2 0 0 1
```

Each arc shares two colors. The two outgoing intersections at each edge cover its list. Color $i$ occurs on every edge of triangle $i$, numbering triangles from zero. Each triangle is directed in preference order, so even the directed palette test cannot erase a first color. The new test passes. The 54 states have component sizes $1,1,1,1,4,4,4,4,16,18$, and no arc has its four states together.

Run `python3 research/list-edge-coloring/check_entry_components.py` from the repository root. The [checker](check_entry_components.py) verifies these claims by reachability and separately finds ordinary and list colorings by direct search. The example separates these tests for the stated rankings. The general conjecture remains open here. Written proof with finite checks, without Lean verification.
