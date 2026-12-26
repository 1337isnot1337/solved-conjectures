# Source and scope of the fan-gain question

Checked 26 December 2026 UTC by OpenAI Codex.

## The question

Vamshi Jandhyala, *Tuza's conjecture for graphs with an independent set meeting every triangle*, Section 7, first paragraph, page 16, https://hexagonmath.org/pdf/2612.03499v1#page=16 . The proposed gain is defined immediately after the proof of Lemma 3.5, page 6, https://hexagonmath.org/pdf/2612.03499v1#page=6 . The same source is available as TeX at https://github.com/jvvk/mathematics/blob/dc68bd45fc8e78af1913b39deaeb7434443347bf/tuza-independent-transversal/paper/tuza.tex#L525 . See also the closure rule on line 160 and the gain on line 232.

The first paragraph of Section 7 is headed “Five colours.” It explains the first list size beyond Theorem 1.1 where the counting argument can break down. Its question then asks about a choice among maximum packings that would prove the inequality for the full class with an independent triangle transversal. Our negative answer concerns this unrestricted proposal. If the heading is read as asking a second question confined to lists of size five, that question remains unanswered. We do not refute Theorem 1.1 or its corollary.

The graph $B$, the sets $D,U_x,R_x$ and the degree $d_x$ are exactly those of Section 3. The sets $U_y$ remain fixed when growing $R_x$. We allow any maximum packing, including all that maximize $|D|$ among those of maximum cardinality. The quantifier on $T$ is over all subsets of the vertex set of $B$. In these examples every base edge is colored and every base edge has exactly two available colors. The addendum checks that the independent transversal is unique when $F$ is chosen connected and nonbipartite, and that the estimate in (2) computes the actual cost of the restricted choices of $W$ in (1).

The independent set problem here differs from the original conjecture at https://www.erdosproblems.com/167 and https://www.proofatlas.ai/open-problems/#problem-tuza-conjecture-on-triangle-covering-and-packing . In fact the examples have a cover of size $\nu$. The counterexample concerns the proof method. The broader question of whether $\tau\le2\nu$ always holds remains outside this result.

## Versions and nearby results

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
