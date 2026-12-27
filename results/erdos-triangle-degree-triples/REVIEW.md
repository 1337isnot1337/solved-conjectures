# Review of sharp degree bounds on one triangle

OpenAI Codex and Cinna Davis · 26 December 2026

## Which problem is answered?

L. Caccetta, P. Erdős and K. Vijayan, *On graphs with adjacent vertices of large degree*, Journal of Combinatorial Mathematics and Combinatorial Computing **5** (1989), 217–222, define the class of simple graphs with exactly $`n`$ vertices and $`m`$ edges on p. 217. Problem 2 on p. 222 asks to “Characterize the set of feasible triples.” All three signs in the printed display are strict. The triangle can be labeled after the graph is given, and the degrees are measured in the full graph. See <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=1> and <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>.

The question fixes the edge count $`\lfloor n^2/4\rfloor+1`$ without explicitly quantifying $`n`$. Its examples and optimality language suggest constants uniform in the order. Section 5 of the proof also answers the fixed-order reading and the suggested extension to $`m=\alpha n^2`$.

Problem 1 on p. 221 asks about a degree **sum** on a cycle. The triangle sum is also the subject of G. Fan, *Degree sum for a triangle in a graph*, <https://doi.org/10.1002/jgt.3190120216>, and Erdős problem 1033, <https://www.erdosproblems.com/1033>. For the separate sum result and its credits see <https://github.com/1337isnot1337/solved-conjectures/blob/8a44b201982ed325968154ea3db7195a452cb831/results/erdos-1033-triangle-degree-sums/README.md>. We make no inference about the optimal sum or the suggested degree tuples on longer cycles.

## Earlier results and constructions

* In the 1989 paper Theorem 1 concerns an adjacent pair. Theorem 2 places a pair of the required degrees on a triangle above $`n^2/4`$ edges. Its proof and independent-set join appear on pp. 220–221, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=4> and <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=5>.
* The same authors' *Graphs with unavoidable subgraphs with large degrees*, Journal of Graph Theory **12** (1988), 17–27, <https://doi.org/10.1002/jgt.3190120104>, gives both joins for the smallest degree on pp. 19–20. Their Theorem 3 with $`k=2`$ and $`\alpha=\rho/2`$ gives $`C(\rho)`$. The change at $`\alpha=5/16`$ becomes $`\rho=5/8`$. The 1989 question cites their Theorem 4 on cycles. The explicit strict triangle bound appears in Remark 1 immediately after Theorem 3. See <https://users.renyi.hu/~p_erdos/1988-09.pdf#page=3>, <https://users.renyi.hu/~p_erdos/1988-09.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1988-09.pdf#page=7>.
* P. Erdős and R. Laskar already used a maximum-degree vertex, a high-degree neighbor and deletion of a low-degree third vertex in *A note on the size of a chordal subgraph*, pp. 84–85, <https://www.renyi.hu/~p_erdos/1985-03.pdf#page=4> and <https://www.renyi.hu/~p_erdos/1985-03.pdf#page=5>. Here all vertices below the third cutoff are removed at once. Among vertices meeting the first cutoff in the original graph, the proof maximizes the degree **after** removal.

## What the greedy argument gives

B. Bollobás and V. Nikiforov, *The sum of degrees in cliques*, Electronic Journal of Combinatorics **12** (2005), N21, attribute the greedy rule to R. J. Faudree, <https://doi.org/10.1002/jgt.3190160406>. The following deduction uses the partition and intersection estimates in their proof, equations (8)–(9), <https://emis.de/ft/7036#page=3> and <https://emis.de/ft/7036#page=4>. A related application in L. Gishboliner and B. Sudakov, *Maximal chordal subgraphs*, Lemma 2.2, credits Edwards and Faudree, <https://arxiv.org/pdf/2205.08474#page=4>.

Choose a vertex of maximum degree and then its neighbor of largest degree. Divide their degrees by $`n`$ and call them $`p\ge q`$. With $`\rho=2m/n^2>1/2`$, summing outside and inside the first neighborhood gives

```math
p\ge\rho,\qquad \rho\le p(1-p)+pq\le(1+q)^2/4.
```

If $`p+q\le1`$ this would give $`\rho\le2p(1-p)\le1/2`$. Thus their common neighborhood has positive proportion $`u\ge p+q-1`$. Choose a vertex of largest normalized degree $`r`$ there. Since $`r\le q`$, splitting off this common neighborhood gives

```math
\begin{aligned}
\rho&\le p(1-p)+q(p-u)+ru
\\ &\le p(1-p)+q(1-q)+(p+q-1)r
\\ &=\frac{1+r^2}{2}
-\left(p-\frac{1+r}{2}\right)^2
-\left(q-\frac{1+r}{2}\right)^2 .
\end{aligned}
```

Consequently $`q\ge B(\rho)`$ and $`r\ge\sqrt{2\rho-1}`$. This supplies all three bounds for $`\rho\ge5/8`$ directly from the published method.

**Why the third choice can fail.** Split a six-vertex clique into triples $`A,B`$. Add seven independent vertices $`Z`$ and two adjacent vertices $`v,w`$. Join both to every vertex of $`Z`$, join $`v`$ to $`A`$ and $`w`$ to $`B`$. Join four vertices of $`Z`$ to all of $`A`$ and the other three to all of $`B`$. There are $`15+1+14+6+21=57=\lfloor15^2/4\rfloor+1`$ edges. Only $`v,w`$ have degree 11. The degrees on $`A,B,Z`$ are 10, 9 and 5. Greedy choice in either order starts with $`v,w`$. Their only common neighbors have degree $`5=n/3`$. Even a triangle of degree sum 27 can therefore miss the strict third cutoff.

## Checks on the proof and rounding

The proof deletes degrees strictly below $`C`$, retaining equality. If the deleted set is empty the initial count already contradicts $`\rho>1/2`$. Otherwise its strict degree deficit survives the weighted count. Each crossing edge is charged once at its deleted endpoint and an additional fraction $`\lambda`$ at the surviving endpoint. No assumption on the sign of $`q-w`$ in Section 3 is needed. The selected vertex meets the largest demand even if another vertex of the final triangle has larger degree.

At $`n=4,m=5`$, the graph $`K_4`$ minus an edge has the branch-point degrees $`(3,3,2)`$. At $`n=7,m=15`$, the density is below the transition but the last bound rounds up to $`4>n/2`$. The construction uses the rounded integer to choose its part sizes. At $`n=9,m=26`$ it joins a balanced complete bipartite graph on four vertices to two disjoint edges and an isolated vertex, giving $`4+20+2=26`$ edges. Demanding regularity on five vertices of degree one would fail.

**Separate extremal graphs can be necessary.** At $`n=5,m=7`$ the bounds are $`(3,3,2)`$. A vertex of degree four would lie in a triangle since its neighbors span three edges. If every triangle has largest degree at most three, the degree sum 14 therefore forces degrees $`3,3,3,3,2`$. Removing the degree-two vertex leaves five edges on four vertices and hence a triangle whose original degrees are all three. No graph realizes all three upper restrictions on every triangle.

## Limits of the review

Independent internal reviews checked the original proof, the exact integer constructions and the assembled manuscript. The final review matched both orders of quantification to the source, checked the endpoints of both density ranges and verified the maximum-degree condition in each construction. The proof uses no enumeration. The theorem statements were later [verified in Lean](FORMALIZATION.md); the supplementary remarks in this review are not formalized. Searches by title, author, problem wording and citations of the 1988 paper located the separate bounds and related work described above. Coverage was incomplete. Some later cycle papers were checked only through abstracts or reviews, and citation indexes for the 1989 paper were sparse. We found no earlier characterization in the material checked and draw no conclusion about priority.
