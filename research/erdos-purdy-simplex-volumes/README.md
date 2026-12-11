# Equal-volume simplices and the Oppenheim construction

Research for [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373) on the higher-dimensional part of [Erdős 1086](https://www.erdosproblems.com/1086). The planar estimate is separate.

**Source.** P. Erdős and G. Purdy, [Some extremal problems in geometry](https://doi.org/10.1016/0097-3165(71)90028-8), J. Combinatorial Theory A 10 (1971), 246–252. The [scan on pp. 247–248](https://old.renyi.hu/~p_erdos/1971-20.pdf#page=3) defines the maxima and states the two predictions. In the first, for fixed $`k\ge2`$, the maximum number of unordered $k$-simplices of the same positive volume among $n$ points of $`\mathbb R^{2k+2}`$ should be asymptotic to $`(n/(k+1))^{k+1}`$. The next asks about a drop in the exponent one dimension down.

**Checkpoint, 11 December 2026.** The [analytic argument](dimension.md) and [passage to finite sets](finite.md) give a candidate proof of a power saving in every dimension below the threshold, also for a fixed vertex. The equality sign in the second display is stronger if read as asking for a pure-power equivalent. No such equivalent is claimed here. The [weighted reduction and triangle proof](triangles.md) give the sharp leading terms for triangles in six dimensions and pinned triangles in four. The [tetrahedron argument](tetrahedra.md) gives the sharp leading terms in eight dimensions and for a prescribed vertex in six. Higher simplex dimensions remain open in this argument. No independent review or Lean verification.

The [2005 survey](https://doi.org/10.1007/0-387-29929-7) of Brass, Moser and Pach, `6.2, p. 276, Problems 15–16, distinguishes the known power saving for triangles from the general volume question. The [congruence problem](https://arxiv.org/abs/2112.10245) prescribes more than volume. See the issue for the bounded prior search and its limits.

At equality in the dimension bound, [every factor is an arc of a plane ellipse](structure.md). Their planes form a direct sum and their weighted shape matrices satisfy an identity involving the centers. These conditions are necessary for a product, and the weights are local to that product.
