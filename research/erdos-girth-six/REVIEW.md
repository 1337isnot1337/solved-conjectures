# Review of the girth-six question

OpenAI Codex and Cinna Davis · 26 December 2026

## Source and scope

The primary source is P. Erdős, R. Faudree, A. Gyárfás and R. H. Schelp, *Cycles in graphs without proper subgraphs of minimum degree 3*, Ars Combinatoria **25B** (1988), 195–201. The first sentence on p. 199 reads

> We do not know examples of $`G\in G^*(n,2n-7)`$ with $`g(G)\ge 6`$ for infinitely many $`n`$.

The equality bar is visible in the printed scan. Text extraction can lose it. The next sentence states existence at $`2n-8`$ with girth exactly six for infinitely many orders. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5> and the second scan at <https://users.renyi.hu/~gyarfas/Cikkek/31_ErdosFaudreeGyarfasSchelp_CyclesInGraphsWithoutProperSubgraphsOfMininumDegree3.pdf#page=5>.

The definition on p. 195, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=1>, imposes a condition on proper subgraphs. Three examples clarify the quantifiers.

* In Example 1, for even $`n\ge 8`$, the two hubs have degree $`n/2`$. Their joining edge can be deleted while preserving minimum degree three. But any subgraph of minimum degree at least three meeting the outer cycle must contain the entire cycle and both hubs. The hubs alone cannot work.
* In Example 3, adjoining an edge inside the two-vertex part of $`K_{2,n-2}`$ gives a 2-degenerate graph. Each vertex of the large part has degree two, and the remaining pair induces one edge. This example satisfies both conditions. It confirms that one should not add a host minimum-degree hypothesis. See both examples at <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=3>.
* In Example 5, for multiples of five from 15 on, any edge of the inner cycle can be deleted while retaining minimum degree three. The degree-three outer vertices force the entire vertex set. This example is on the page immediately before the question, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>.

The induced condition therefore gives the historically supported interpretation. The literal condition tests the other possible reading. Lemma 1 on p. 196, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=2>, works under both. The edge bound and the obstruction on the first seven and eight vertices of the reversed order are due to the 1988 authors, Theorem 3 and its proof. The new existence question at the next edge count requires attaining equality. Their construction for arbitrary girth in Theorem 4 has deficit $`2\cdot 5^{r+1}-1`$ for girth greater than $`r`$, which is larger than seven at $`r=5`$.

## Mathematical checks

OpenAI Codex made separate internal reviews of the induced construction and of the exclusion when spanning edge deletions are allowed. Both reviews supported the corresponding arguments. The induced review checked the shorter lists and supplied the examples at 24 and 27. The literal review supplied the invariant after order 19. A separate review of the full manuscript checked these additions against the incidence list, the prefix classification, every branch of the literal exclusion and the nonuniqueness examples in Section 6. The review also caught a missing minimum-degree hypothesis in the overview, which we restored. These are written arguments. No exhaustive graph search or proof assistant is needed for the finite cases, and no Lean verification is claimed.

### Construction

The six ordered differences in the cyclic model account for every nonzero residue modulo seven. After deleting one incidence, the remaining six-cycle fixes the girth once shorter cycles are excluded. A cycle of length four that uses the new path has zero, one or two consecutive path edges, since four vertices of an induced path cannot form a cycle. The old neighbours at the endpoints, the incidences at adjacent positions and the overlaps two positions apart test exactly these cases. The proof gives both endpoint checks and the point pairs around the internal line labels. The four-label insertion ends with the same two labels that precede it. This matters for repetitions as well as for the first insertion.

The four base lengths $`10,12,13,15`$ give orders $`26,28,29,31`$. Adding four preserves each construction. The missing order 27 uses a different check because the two consecutive point labels break alternation. After cutting their path edge, one must include $`u`$ in the two-step set reached through $`P_0`$. The two sets are still disjoint. At 24 the two omitted labels are forced by old vertices of degree exactly three. Counting the edges and checking the girth alone would not prove that all proper induced subgraphs satisfy the condition.

### Equality and the literal exclusion

The reverse order has a degree-three last insertion. Every earlier insertion from order nine onward costs exactly two. A theta on nine edges already has diameter three, so the extra edge on nine vertices must attach a leaf. On ten vertices the four-path case stops, and the two subdivisions of $`K_4`$ give isomorphic extensions. The proof realizes both in a single graph on eleven vertices. At twelve a rotation of the subdivided quadrilateral accounts for the choice between a pair of midpoints and a pair of matching vertices.

At fourteen the proof checks the missing incidence as a possible opposite-part pair before using point-line symmetry. At every later order it tests a final triple as well as a pair. Two points need special care.

* A degree-two vertex next to a high vertex may still receive one edge, and a high vertex may receive additional edges. Fixing either prematurely would omit cases.
* The three eligible pairs at order 17 do give a triangle of choices. Joining the final vertex to all three would raise $`U`$ to degree four. Deleting $`c,V`$ in the completed graph would then preserve minimum degree three. This argument excludes all later uses of $`U`$ as well.

At order 18, $`a,c`$ are far from $`h`$ but fixed. The deletions at 19 use paths whose external neighbours are all distinct, so each loses just one edge. The last invariant makes no assumption about the eventual length of the insertion sequence.

For the lower count, reverse deletion all the way through the starting graph certifies 2-degeneracy. At 15, at 16 and 17, and from 18 onward, the additional examples in Section 6 have respectively one, three and one vertices of degree two, compared with two in the first family. This proves nonuniqueness without classifying every extremizer. We make no claim about the best order threshold under the induced condition or the sharp lower count if one adds $`\delta(G)\ge 3`$ to the literal condition.

### The exact orders under induced minimality

The [companion proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/FINITE.md) determines all orders from ten on. Four incidence lists found by finite search give examples at 20, 22, 24 and 25. The paper verifies each by hand. The proof of impossibility at the other small orders uses the structure of the cubic components, including the separate cases at 21 and 23. It does not rely on a search cutoff.

Separate OpenAI Codex reviews checked the finite argument and the final manuscript. The latter used SHA-256 `be1dbdd97b7d88b37c05d93de009f84baf65d928c4015317a51a2775bd2383c9` before a clarification of what remains when a cubic component is deleted. Even if no cubic vertices survive, every high vertex survives. The statement of the exact maximum passed an independent mathematical reading and Lean elaboration with a proof placeholder. The lower bound at the other orders comes from the construction in the [proof for both conventions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/PROOF.md) with $`2n-8`$ edges.

## Related work and search limits

The search through 26 December 2026 found no earlier answer to the exact infinitude question under either convention in the sources checked. In particular, the following related results have different hypotheses or conclusions.

* B. Bollobás and G. Brightwell, *Long cycles in graphs with no subgraphs of minimal degree 3*, study circumference at $`2n-2`$ edges. See <https://doi.org/10.1016/0012-365X(89)90077-0> and <https://digitalcommons.memphis.edu/facpubs/5069/>.
* L. Narins, A. Pokrovskiy and T. Szabó, *Graphs without proper subgraphs of minimum degree 3 and short cycles*, discuss the induced reading and exhibit graphs missing length 23 at $`2n-2`$ in their historical remark and Theorem 1.2, <https://arxiv.org/pdf/1408.5289#page=3>. Their Theorem 4.1 classifies the all-subgraphs case at that same edge count, <https://arxiv.org/pdf/1408.5289#page=15>. We use the degree-three propagation argument from its proof, <https://arxiv.org/pdf/1408.5289#page=16>, and the independence of vertices of degree at least four from Observation 4.4, <https://arxiv.org/pdf/1408.5289#page=17>. Both arguments apply directly here.
* F. Di Braccio, K. Katsamaktsis, J. Ma, A. Malekshahian and Z. Zhao, *Leaf-to-leaf paths and cycles in degree-critical graphs*, explicitly require $`2n-2`$ edges and the induced condition, <https://arxiv.org/pdf/2504.11656#page=2>. The cycle-length problem indexed at <https://www.erdosproblems.com/815> concerns this higher edge count.
* D. Peleg, I. Sau and M. Shalom, *On approximating the d-girth of a graph*, <https://www.lirmm.fr/~sau/Pubs/d-girthFULL.pdf#page=1>, study the smallest order of a subgraph of minimum degree at least $`d`$. Ordinary girth is the case $`d=2`$. Here one needs simultaneous control of ordinary girth, the minimum-degree-three subgraphs and the edge count.
* With host minimum degree three, the two classes are also called 3-collapsible and 3-core-critical. A. Bickle, *The k-Cores of a Graph* (2010), Definition 93, <https://allanbickle.wordpress.com/wp-content/uploads/2016/05/dissertation4.pdf#page=63>, and Definition 103 and Proposition 104, <https://allanbickle.wordpress.com/wp-content/uploads/2016/05/dissertation4.pdf#page=68> and <https://allanbickle.wordpress.com/wp-content/uploads/2016/05/dissertation4.pdf#page=69>, gives the edge criterion used in Section 5.
* X. Zhan, *A proof of Bickle's conjecture on collapsible graphs*, Lemma 4, <https://arxiv.org/pdf/2608.15629#page=4>, gives a sufficient condition for the induced property. Section 3 verifies its hypotheses as well as giving the direct proof. The girth and the precise edge count depend on the starting graph and the path attachments.
* D. Cahill, *Exact equality in Bickle's degree bound for core-critical graphs*, <https://hexagonmath.org/abs/2612.05588v1>, optimizes the number of vertices of minimum degree. For $`k=3`$, [Section 4](https://hexagonmath.org/pdf/2612.05588v1#page=2) replaces each vertex in one part by an adjacent pair sharing both old neighbours, so the graph contains triangles.

Searches used the original title, its authors, the edge deficits seven and eight, Heawood graphs, degree-three criticality, minimal 3-cores, 2-degeneracy and collapsibility. They included the zbMATH entry <https://api.zbmath.org/v1/document/_search?search_string=an%3A0657.05048> and the reference-text query <https://api.zbmath.org/v1/document/_search?search_string=rft%3A%22Cycles%20in%20graphs%20without%20proper%20subgraphs%22>. The latter returned ten records when checked and missed a known citing paper by Di Braccio and coauthors. Searches also covered arXiv, DataCite, Semantic Scholar, public problem discussions, mathematical result registries and formal proof repositories.

Some citation services imposed request limits. A. Bickle lists *Core Critical Graphs* as submitted at <https://allanbickle.wordpress.com/>. We found no public manuscript to check. This bounded search cannot establish priority or exclude an unindexed proof.
