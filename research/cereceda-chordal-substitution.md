# Cereceda’s conjecture: quadratic recoloring under chordal substitution

14 December 2026. Structural theorem; the unrestricted conjecture remains open. Direct written self-audit only; no independent review, formal verification, or priority claim.

## The theorem

Start from one-vertex graphs and take any finite hierarchy of vertex substitutions into chordal template graphs. A substitution replaces the vertices of a template Q by arbitrary nonempty graphs H_i already constructed: join two entire modules when their template vertices are adjacent, and otherwise add no crossing edges. Disjoint unions are included. The result need not be chordal: a K₂ template with two independent two-vertex modules already gives an induced four-cycle.

Let G in this class have n vertices and chromatic number r. At any palette size k≥r+1, any two proper colorings can be joined by single-vertex moves with **at most (3ʳ−2)n moves per vertex**, hence at most (3ʳ−2)n² overall. In particular, for d-degenerate members, this proves Cereceda’s O_d(n²) bound at k=d+2. The theorem allows arbitrarily many levels of substitutions in its input description; the bound depends on the chromatic number, not the displayed depth.

## Quantitative clique-skeleton lifting

The next argument works for any template, not just a chordal one. For a node G=Q[H_i], put r_i=χ(H_i), and let X be the clique skeleton formed by substituting a clique of size r_i at each i. Write M for its total number of vertices. Then χ(X)=χ(G). A proper coloring of G restricts to at least r_i colors on H_i, and adjacent modules have disjoint palettes; choose r_i of each to color the corresponding clique. Conversely any coloring of X gives a palette of size r_i to each H_i, and proper r_i-colorings lift it. Fix a skeleton target coloring γ using exactly χ(G) colors. Under k≥χ(G)+1 there is a global spare color absent from γ.

Assume that for each child H_i every pair of proper colorings with at least r_i+1 colors can be joined by at most L_i moves per vertex; assume similarly S moves per skeleton vertex at palette size k. We claim a bound of **3L_i+2S for each original vertex in H_i**. The three child calls and two skeleton calls are as follows.

1. Normalize the first endpoint, one module at a time. Hold exterior colors fixed and restrict the allowed palette to colors not used by any adjacent module. Its size is at least r_i, since the current coloring uses at least r_i colors there. If exactly r_i colors are available, the module already uses exactly r_i. Otherwise the child bound transforms it to a coloring using r_i of its available colors. The same procedure independently normalizes the second endpoint. Thus each original vertex is charged at most L_i in each of these two passes. No spare outside color is assumed at the initial endpoints.
2. Each normalized endpoint supplies a proper skeleton coloring by assigning the r_i distinct module colors to the r_i clique vertices. Use a skeleton path to γ. For each skeleton move, recolor all original vertices corresponding to that clique vertex’s current color, one at a time. The new color is absent from the rest of the module and all adjacent modules, by the proper skeleton move. The class is independent. At the end of the move that entire class tracks the same clique vertex, so each original vertex follows one fixed skeleton vertex during each lifted path and makes at most S moves in it. This is the reason a *per-vertex* bound on the skeleton gives 2S, not 2r_i S, for each original vertex.
3. The two reached colorings use exactly the same γ palette on each module, but possibly different internal partitions. Work in one module at a time. Keep all other modules on their γ palettes and allow only this module’s r_i γ colors and the global spare. Its own γ colors are absent on adjacent modules, and so is the spare. The child hypothesis transforms the two internal colorings at cost at most L_i moves per vertex. The module finishes without the spare, so it is available to the next module. Finally reverse the second endpoint’s lifted path and normalization. This is the third child call.

Thus the lifting cost is valid even if the module’s partition into its minimum number of colors is not unique, and even if an initial local palette has no spare.

## Chordal hierarchies and the constant

When Q is chordal, X is chordal. An induced cycle of length at least four cannot use two vertices from one clique: such vertices would be adjacent true twins (equal closed neighborhoods), and a cycle of length at least four has no such pair in its induced subgraph. With at most one vertex per clique, the cycle would project to an induced cycle in Q. Therefore the individual-vertex bound of [Bonamy–Johnson–Lignos–Patel–Paulusma, Theorem 2.1 and Section 3.1](https://matthewjohnsondurham.github.io/papers/pinching.pdf) applies to X with S=2M.

For the recursion we may work separately on connected components. The class is closed under taking induced subgraphs: restrict each module to the induced subset, discard empty modules and restrict the chordal template; apply this recursively. Thus a connected component can be treated by the same theorem. For a nontrivial connected substitution using two or more modules, the template is connected. Every child then has a neighboring nonempty module; joined palettes are disjoint, so r_i≤r−1. Templates with a single vertex need not be used. This strict decrease in chromatic number, rather than a bound on the apparent depth, controls the cost.

Induct on r, handling disconnected components independently with the bound for their orders and chromatic numbers. Formally, one may first prove the connected case at r using all graphs of smaller chromatic number, then take disjoint unions at r. For r=1 the graph is independent and each vertex needs at most one move. At r≥2 the child bound is L_i≤(3^(r−1)−2)|V(H_i)|. Since M≤n, the bound just proved is at most
```
3(3^(r−1)−2)n+4n = (3^r−2)n.
```
This proves the claim. The proof works just as well whenever the actual clique skeletons in a supplied substitution hierarchy have the cited individual-vertex bound at one spare color, even if the templates are not chordal.

## Attribution and boundary

[Belavadi, Cameron and Sintiari, Lemmas 4–5 and Theorem 10](https://arxiv.org/abs/2405.06446) already develop clique skeletons, palette compression, and class-by-class lifting for connectivity. The construction explicitly uses their mechanism. The result here is the quantitative accounting through arbitrarily nested substitutions, with a three-call child bound, one-spare reconciliation, and a bound depending only on chromatic number and n. [Bonamy et al.](https://matthewjohnsondurham.github.io/papers/pinching.pdf) supply the earlier per-vertex bound on chordal graphs. This note does not claim the skeleton method or chordal bound as new, nor a priority claim for its quantitative corollary. The argument has no guarantee for prime quotients without an individual recoloring bound at one spare color. It does not settle unrestricted Cereceda.
