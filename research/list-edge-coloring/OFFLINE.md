# List edge coloring with repeated intersections on odd cycles

[ProofAtlas 350](https://www.proofatlas.ai/open-problems/#problem-list-edge-coloring-conjecture) · [Research issue #2233](https://github.com/1337isnot1337/solved-conjectures/issues/2233)

**Partial theorem.** Fix a finite loopless multigraph $G$ with an ordinary proper $k$-edge-coloring. Give each edge a finite list of at least $k$ colors. The conjecture asks for a proper coloring from these lists in complete generality, taking $`k=\chi'(G)`$. See [Dhawan, introduction](https://arxiv.org/pdf/2307.12094#page=1). The sufficient condition here uses the actual lists. It applies on some regular nonbipartite graphs where the [fixed kernel-perfect orientation criterion](https://github.com/1337isnot1337/solved-conjectures/blob/c9b02de5d94155f846273fc2721847b01bc27dec/results/list-edge-coloring/PROOF.md) fails. All lists are known in advance.

## A palette test

Start with the palette $Q$ of all colors. Repeatedly erase a color $c$ from $Q$ if there is **no** simple odd cycle in $G$ with both properties below.

* Every edge on the cycle lists $c$.
* Every two consecutive edges, including the last and first, share some color of $Q$ other than $c$. This second color can vary from turn to turn.

**If the test empties the palette, a proper list edge coloring exists.** Erasure is only a test. It does not delete the color from the instance to be colored. A color eligible for erasure remains eligible as other colors are erased.

For instance, it suffices that all but two colors have bipartite supports and that the edges listing both exceptional colors form a bipartite subgraph. Erase the ordinary colors first. Another sufficient condition is that every pair of incident edges shares at most one color. Below we give an example where every single color has nonbipartite support.

There is a stronger directed version. At each vertex give its incident edges distinct ranks, preferring smaller ranks. Draw an arc $`e\to f`$ whenever $f$ is preferred to $e$ at a common endpoint, counting the same arc only once and allowing opposite arcs. Suppose the outdegree of each edge is less than its list size. Then one may restrict the test to cycles traversable so that each successor has smaller rank than its predecessor at their meeting vertex.

Such rankings always exist here. Pair off the ordinary coloring classes. Each pair forms paths and even cycles, possibly including digons, which we direct consistently. Give the pair numbered $i$ from zero ranks $i$ at tails and $k-1-i$ at heads. An unpaired class gets the middle rank at both ends. Ranks are distinct locally, and the sum on every edge is $k-1$. The number of outgoing neighbors is at most that sum. This uses the rank construction from the [balanced-budget argument](../list-edge-coloring-balanced-kernel-barrier.md) without requiring kernel perfection.

## What must survive in a bad assignment

Assume the given lists are uncolorable. Keep the ranking arcs fixed, but call an arc active only when the two remaining lists intersect. Among uncolorable restrictions to subsets of edges and **nonempty sublists** $S_e$, subject to

```math
|S_e|\ge 1+d^+(e)
```

for the current active arcs, minimize the sum of list sizes. There is an initial candidate by hypothesis. Removing a color or an edge never creates any active arc. All the following properties hold simultaneously.

**Property 1.** Each $`|S_e|=1+d^+(e)\ge 2`$.
**Property 2.** With $`I_{ef}=S_e\cap S_f`$, every nonempty subset $U$ of active outgoing neighbors of $e$ satisfies

```math
\left|\bigcup_{f\in U} I_{ef}\right|\ge |U|+1.
```

**Property 3.** For every remaining color $c$, every sink strongly connected component of the arc digraph on the edges still listing $c$ has no kernel. Each such component contains the edges of a directed preference cycle of odd length in the original multigraph.
**Property 4.** There is no closed nonempty sequence of transitions

```math
(e_i,c_i)\longrightarrow(e_{i+1},c_{i+1}),\qquad
I_{e_i e_{i+1}}=\{c_i,c_{i+1}\},\quad c_i\ne c_{i+1},
```

where the underlying ordered arcs $`e_i\to e_{i+1}`$ are active and pairwise distinct. Repeated vertices are allowed.

**Proof of 1 and 2.** Any strict slack permits removing an arbitrary list entry, preserving uncolorability and the budget. If $e$ has outdegree zero, color it with its sole color and remove it, deleting that color at all its neighbors. Every edge losing a color had an outgoing arc to $e$ and so retains the budget and a nonempty list. A coloring of the smaller instance would extend. This contradicts minimality. For 2, if the union has size at most $|U|$, delete that union just at $e$. The list stays nonempty and at least $|U|$ arcs disappear there. This is again a smaller feasible bad instance. In particular **every active pair shares at least two colors**, and the outgoing intersections at each edge cover its full remaining list.

**Proof of 3.** A kernel is an independent set reached by an arc from each vertex outside it. If such a kernel $K$ existed in the sink component, give $c$ to its edges. They form a matching because all list $c$ and incident edges have at least one arc between them. Remove $K$ and delete $c$ on all remaining neighbors of $K$. Any losing edge inside the component has an arc to $K$ by the kernel property. Any losing edge outside has one too, since there is no arc out of the component to another edge listing $c$. Thus all budgets survive, and any coloring of the smaller instance extends. This is impossible.

For clarity we justify the odd-cycle conclusion for multigraphs. On a set of edges all listing $c$ every incidence arc is active. Apply the [Borodin–Kostochka–Woodall characterization](https://doi.org/10.1016/S0012-365X(98)00091-0), also stated as [McDonald, Theorem 2](https://arxiv.org/pdf/1508.01820#page=4). Failure of kernel perfection gives either a clique without a kernel or a directed odd cycle with neither a chord nor a reverse arc along it. At length at least five, a chordless cycle of the line graph comes from a simple cycle in $G$. Indeed, two consecutive edges cannot be parallel since the preceding edge would make a chord. The successive meeting vertices must all be distinct since any repetition gives a chord. A directed triangle with no reverse arc is itself a clique without a kernel.

A clique is a star or lies on the three sides of a triangle, allowing parallel copies. This follows by taking two nonparallel edges and considering how a third can meet both. A star has the locally first edge as a kernel. In a triangle clique without a kernel, every edge has an outgoing arc with no reverse arc, since otherwise that edge alone would be a kernel. Take a shortest cycle of these one-way arcs. Consecutive parallel edges are impossible. Both endpoints agree on their relative order, so transitivity at the endpoint used for the next comparison gives a one-way shortcut, including when all three are parallel. Between different sides every comparison is one-way. Hence in a cycle longer than three every nonconsecutive pair would have to lie on the same side, since a one-way chord shortens the cycle. Only an alternating four-cycle on two sides could do this, and those comparisons use a single strict vertex order. We obtain a directed triangle on three different sides, as required.

**Proof of 4.** At every visited edge erase simultaneously all colors with which it occurs in the sequence. Every traversed arc vanishes, since its two intersection colors were deleted at opposite ends. At each edge the number of erased colors is at most the number of distinct outgoing arcs traversed there. Thus the budget and nonemptiness persist. Shrinking lists preserves uncolorability, contradicting minimality. Counting an arc twice could invalidate this argument.

**Proof of the test.** Let $P$ be the palette of the minimal restriction. For every $c$ in $P$, property 3 supplies a directed odd cycle all of whose edges still list $c$. By 2 each consecutive pair shares a second color in $P$. These witnesses persist in the original instance whenever $Q$ contains $P$. Consequently no first erasure of a member of $P$ is possible. This proves both versions by contraposition.

## Example and limit

Use seven copies of $K_4$ with one edge $xy$ removed in each copy. Join $y$ of each copy to $x$ of the next cyclically. This connected cubic graph is 3-edge-colorable by repeating a factorization of $K_4$ and giving the joining edges the color of $xy$.

As lists use the seven triples obtained by translating $`\{0,1,3\}`$ modulo seven. Each pair of distinct triples meets once, since the six nonzero differences occur exactly once. In copy $i$ choose a triangle and give its edges the three different triples through $i$. Use two other distinct triples on the two remaining internal edges. For each joining edge choose any triple different from the at most four on its incident edges. Joining edges form a matching. Thus adjacent lists intersect exactly once, although every color covers a triangle. The test succeeds regardless of the choice of rankings.

At the opposite extreme, equal lists on a nonbipartite graph stop the undirected test immediately for $`k\ge2`$, even though the given ordinary coloring solves that instance. Thus failure to empty the palette says nothing by itself about uncolorability. The residual conditions refer to **sublists on a subgraph**. They cannot be combined with statements about all original lists without checking their hypotheses anew.

## Checks and scope

The written self-check covers parallel comparisons, tight lists of size one, loss of colors outside a sink component, and the need for distinct charged arcs in 4. The [small check](check_offline.py) separately tests the list criterion and the example. The older catalogued kernel barrier and absorbing bands concern different hypotheses. No independent review, Lean verification, or assertion of priority. This leaves the general equality open.
