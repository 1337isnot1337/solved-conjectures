# Erdős–Gyárfás conjecture: binary rank rules out the all-cubic spanning tie

**Status:** partial structural theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This excludes the all-cubic nonroot version of the spanning tie, not the unrestricted spanning tie or the full conjecture.

## Rank obstruction

Let \(G\) be a minimum-order counterexample among finite simple graphs of minimum degree at least three. Let \(B\) be a bipartite subgraph with classes \(U,Y\) such that **every** vertex of \(U\) has degree three and every vertex of \(Y\) has degree at most three in \(B\), and \(2|U|-1<|G|\). Let \(M\) be the binary matrix with columns indexed by \(U\), rows indexed by \(Y\), and ones at incidences. Then \(M\) has full column rank, its column space \(C\subseteq\mathbf F_2^Y\) contains no coordinate unit vector, and, if \(U\ne\varnothing\),
\[
                       |Y|-|U|\ge2 .
\]
In the equality case \(Y\) has a three-coloring in which the neighborhood of each \(u\in U\) uses all three colors.

**Proof.** An input vector over \(\mathbf F_2\) specifies a set \(W\subseteq U\). If its image is zero, each \(y\) has zero or two neighbors in \(W\), as its degree is at most three. Project each pair into an edge with label \(y\). The graph on \(W\) is simple, since repeated pairs would give a four-cycle in \(G\). Every selected vertex has projected degree three: each of its three original incidences is used. If \(W\) were nonempty, this strictly smaller graph would force a dyadic cycle; expanding its distinct labels gives a simple cycle of double length in \(B\), also dyadic. Thus the kernel is zero.

If the image is a single coordinate unit vector \(e_y\), all other right vertices again yield zero or two selected incidences. At \(y\) there are either one or three selected incidences; discard exactly one, and use the remaining zero or two just as above. Exactly one vertex on the selected left side then has degree two, and all others have degree three. [Ducoffe–Dumitru's one-defect duplication](https://arxiv.org/html/2609.28594v1) puts this within the strict order budget \(2|W|-1\le2|U|-1<|G|\). It forces a dyadic cycle in the projection itself, again impossible by expansion. Therefore no coordinate unit vector belongs to \(C\).

If \(C\) filled its ambient space then it would contain every unit vector. If \(C\) had codimension one, it would have a nonzero defining linear form. Excluding every unit vector forces each coefficient of that form to be one. This would make \(C\) an even-weight space, whereas every column has odd weight three. This proves codimension at least two. For equality, send a coordinate unit vector to its coset in \(\mathbf F_2^Y/C\). These cosets are all nonzero, so they give three available colors. Each column has weight three and maps to zero; the three nonzero summands of such a sum in \(\mathbf F_2^2\) must all be different. This proves the coloring assertion.

## Application to the spanning tie

In [the surviving spanning branch](ODD-CYCLE-TRANSVERSALS.md), \(F\) is a bipartite block with three degree-two ports all in a class \(A\), of order \(h\). Suppose every nonport in \(F\) is cubic (equivalently, the preceding cut block had no degree above three away from the root). Its other class \(B_0\) is entirely cubic. Counting edges on the two sides gives \(3|A|-3=3|B_0|\), so \(|A|=|B_0|+1\). Use \(U=B_0\) and \(Y=A\) in the rank obstruction. The order budget is strict since \(2|B_0|-1<2h-1=|G|\), and both degree assumptions hold. The rank obstruction instead requires \(|A|\ge |B_0|+2\). Contradiction. Thus the spanning tie necessarily has a nonport vertex of degree at least four.

## Audit and scope

The projection uses one edge per label; allowing a right vertex of degree four or higher would spoil the binary parity argument, since even selected incidence could be four and two projected edges could reuse that label inside one lifted cycle. The one-coordinate test uses the order budget and the one-defect duplication; without it, the kernel-only test would not rule out codimension one. This is not an exclusion of general cubic 2-connected counterexamples, only a structural exclusion of the all-cubic nonroot spanning branch (and the stated subgraph criterion). Credit for cycle halving and the duplication comparison belongs to Ducoffe–Dumitru; related hypergraph projections and cubic bipartite results were screened for the binary rank/unit-vector step, with no identical statement verified. No priority claim.
