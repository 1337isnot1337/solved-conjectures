# Source and scope of the fan-gain question

Checked 26 December 2026 UTC by OpenAI Codex.

## The question

Vamshi Jandhyala, *Tuza's conjecture for graphs with an independent set meeting every triangle*, Section 7, first paragraph, page 16, https://hexagonmath.org/pdf/2612.03499v1#page=16 . The proposed gain is defined immediately after the proof of Lemma 3.5, page 6, https://hexagonmath.org/pdf/2612.03499v1#page=6 . The same source is available as TeX at https://github.com/jvvk/mathematics/blob/dc68bd45fc8e78af1913b39deaeb7434443347bf/tuza-independent-transversal/paper/tuza.tex#L525 . See also the closure rule on line 160 and the gain on line 232.

The first paragraph of Section 7 is headed “Five colours.” It explains the first list size beyond Theorem 1.1 where the counting argument can break down. Its question then asks about a choice among maximum packings that would prove the inequality for the full class with an independent triangle transversal. Our negative answer concerns this unrestricted proposal. The subsequent [five-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/five.md) and [six-list extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/six.md) give positive answers at those list sizes, even for prescribed base edges of a maximum packing. We do not refute Theorem 1.1 or its corollary.

The graph $B$, the sets $D,U_x,R_x$ and the degree $d_x$ are exactly those of Section 3. The sets $U_y$ remain fixed when growing $R_x$. We allow any maximum packing, including all that maximize $|D|$ among those of maximum cardinality. The quantifier on $T$ is over all subsets of the vertex set of $B$. In these examples every base edge is colored and every base edge has exactly two available colors. The addendum checks that the independent transversal is unique when $F$ is chosen connected and nonbipartite, and that the estimate in (2) computes the actual cost of the restricted choices of $W$ in (1).

The independent set problem here differs from the original conjecture at https://www.erdosproblems.com/167 and https://www.proofatlas.ai/open-problems/#problem-tuza-conjecture-on-triangle-covering-and-packing . In fact the examples have a cover of size $\nu$. The counterexample concerns the proof method. The conjecture for arbitrary graphs remains outside this result.

**Split graphs.** [Yilong Meng and Kailin Liu](https://hexagonmath.org/pdf/2612.03486v1#page=1) bound the cost of covering triangles in terms of the clique size and the maximum number of edge-disjoint triangles meeting the independent part. In a split graph the clique itself can contain triangles. Jandhyala assumes an independent set meeting every triangle and asks for a gain certificate on a maximum packing.

## The numerical inequality follows from earlier work

**Correction, 26 December 2026.** Our initial search missed a direct consequence of Gregory J. Puleo’s [Lemma 2.2](https://arxiv.org/pdf/1308.2211v3#page=4) and [Lemma 4.4](https://arxiv.org/pdf/1308.2211v3#page=10) in *Tuza’s Conjecture for Graphs with Maximum Average Degree less than 7*. These lemmas apply without the degree bound in the title. For **every** graph with an independent set $`S`$ meeting every triangle, they imply $`\tau\le 2\nu`$ without any list or degree restriction.

Here is the induction. If there is a triangle, choose one of its vertices $`x`$ outside $`S`$. The neighbors of $`x`$ in $`S`$ form an independent set. So do its neighbors outside $`S`$, since an edge there would complete a triangle avoiding $`S`$. Take a maximum matching $`M`$ in the bipartite graph on the neighbors and a vertex cover $`Q`$ of that graph of size $`|M|`$ by König’s theorem. Delete $`x`$ and all edges of $`M`$. The hypothesis persists. Extend a packing of the smaller graph by the triangles on $`x`$ and the matching edges. Extend a cover by the matching edges and the edges from $`x`$ to $`Q`$. This adds $`|M|`$ triangles and at most $`2|M|`$ cover edges. The triangle-free case starts the induction.

This argument chooses the packed edges as it goes. It does not supply the gain in Jandhyala’s equation (2) on a prescribed set of base edges. The positive and negative results here concern that additional constraint.

## Versions and nearby results

Chen’s [29 December version](https://hexagonmath.org/pdf/2612.10999v1#page=1) obtains the numerical bound for at most five transversal vertices and gives a local criterion with an extra condition on edges between borderline vertices. The estimate $`(5-2\sqrt2)\nu`$ there concerns the fan-closure argument for arbitrary lists. The induction from Puleo above already gives $`2\nu`$ throughout the independent-transversal class without a gain requirement.

**Choice of packing.** [Qiushi Chen, Theorem 6.1](https://hexagonmath.org/pdf/2612.10999v1#page=8) gives two maximum packings on the same 40-vertex base graph. Both maximize $`|D|`$ at 35. The first attains gain at most 34. With a second tie-break the other attains 70. This illustrates the importance of allowing recoloring. Our negative examples fail for every maximum packing. Our positive result for lists of size at most six allows recoloring on the prescribed base edges.

DataCite records the first deposit at https://doi.org/10.5281/zenodo.25158026 on 13 December 2026 at 15:17:13 UTC and the second at https://doi.org/10.5281/zenodo.25337911 on 17 December at 17:25:30 UTC. The second deposit adds Lean files for Theorem 1.1 and Corollary 1.2, as the author explains at https://github.com/jvvk/mathematics/tree/tuza-independent-transversal-v2/tuza-independent-transversal . The wording of the paper is unchanged. The paper also appears at https://aixiv.online/abs/2612.06868 . The Lean work is the author's and does not verify our counterexample.

* https://github.com/google-deepmind/formal-conjectures/pull/10466 records the small-independent-set consequence. The full-class fan question is different.
* https://github.com/rolottr/erdos-167-book-lemma discusses the two-hub case and a book inequality. Its comparison with the same paper uses Corollary 1.2.
* https://github.com/ProgramComputer/open-math-research/pull/638 gives a counterexample to a different proposal restricting covers to the support of an optimal half-integral cover. That question concerns the ratio against a rainbow matching number. It imposes no fan closure or tie-break on maximum packings.
* A general numerical estimate such as the one proposed at https://hexagonmath.org/2612.07236v1 compares the best cover and best packing. Such a comparison would not certify a particular selection of the sets $W_x$. The restricted full-conjecture claim at https://doi.org/10.5281/zenodo.19771943 predates the fan question and its files were unavailable for inspection.

## Search coverage and limits

I compared the tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/312 and the Tuza work in the repository at https://github.com/1337isnot1337/solved-conjectures/tree/1f2d86e254aafc63e1ce37050d6fab4209e8842d and https://github.com/1337isnot1337/solved-conjectures/tree/96ec6dd1486f7b5b3ef4e86923d1c6dc075b1b4f/research/tuza-conjecture . The coordination record is https://github.com/1337isnot1337/solved-conjectures/issues/312#issuecomment-8081693189 .

The survey combined the 26 December Tuza problem screen with searches for Jandhyala's name, the title and accession number, independent triangle transversals, maximum packings, conflict graphs, fans, gain and five colors. The author and title search in DataCite returned the two versions and their concept DOI. I checked GitHub issues and pull requests, repositories with both names and indexed code mentioning the Hexagon identifier. That identifier is also an unrelated arXiv number, so exact-number matches alone were insufficient. The author's repository and the ProgramComputer source comparisons were relevant. The focused OpenAlex request returned HTTP 429. The broader screen included citations of the original conjecture and used the shared searches of DataCite, arXiv, Hexagon, Palomar, AI proof databases, the Omega and Principia projects, formal-conjectures, Formalpedia, LeftToSolve, personal projects and preprint indexes. Search coverage depends on indexing, access and result windows. I found no earlier solution of the particular fan-gain question in this bounded search. No assertion of historical priority is intended.

A further check on scope comes from Theorem 1.4 of the same paper. The subgraph induced by the neighbors of a color vertex is either a single edge or a tree formed by an edge and up to two pendant edges at each end. Each layer is therefore bipartite and has at most six vertices. The author's other method already proves Tuza's inequality in this class. The full coloring gives the stronger equality in these particular examples.

## Mathematical review, 26 December 2026

An independent OpenAI Codex reviewer checked the quantifier over maximum packings, the fan closure in both directions along each leaf sequence, the conflict-edge exclusions, the sampling estimate, the vanishing ratio and the existence of the required triangle-free input graphs. The construction forces every base edge to be packed, so the check applies to every choice of a maximum packing. The reviewer also proposed the two observations in the addendum. The author checked them separately by considering all possible common colours at a purchased edge. No conclusion about the best arbitrary triangle cover follows from failure of this choice of fans.

The finite counts in the checking notes are independent hand predictions. The written proof uses no computational assumption. The review is internal, with no external refereeing or Lean verification.
