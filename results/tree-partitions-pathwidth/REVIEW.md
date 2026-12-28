# Review and sources for tree-partitions of graphs with given pathwidth

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3442)

## Exact target

David R. Wood, *Tree-partitions of graphs with given pathwidth*, [arXiv 2605.27780](https://arxiv.org/abs/2605.27780), version 1 of 27 May 2026. The [last paragraph of Section 3](https://arxiv.org/pdf/2605.27780#page=8) asks for the optimal width bound in his Theorem 3, and in particular for functions $`f`$ and $`g`$ with $`f(k,d)\in o(k^2d)`$ such that every graph $`G`$ with pathwidth $`k`$ and maximum degree $`d`$ has a $`T`$-partition of width at most $`f(k,d)`$ for some tree $`T`$ with pathwidth at most $`g(k)`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tree-partitions-pathwidth/PROOF.md) gives such functions with $`f(k,d)=74d(k+1)`$ for $`d\ge1`$, and shows that $`f(k,d)=\Omega(kd)`$ is necessary for all $`k,d\ge3`$ and every $`g`$.

**What is not settled.** Theorem 3 of Wood has the bound $`2k+1`$ for the pathwidth of the tree. With this bound we get width $`O(k(d+\log^*k))`$, which has the optimal order if $`d\ge\log^*k+C`$ for a constant $`C`$. The exact constants, the case $`k=2`$, and the range of smaller $`d`$ with a tree of pathwidth $`O(k)`$ remain open here.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `3fb05b31409d69da18d8c14cbaa84969afe1645a0ca25b4dec69d31490ca6fd8` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/22bcba68e0473963bd3778a218cf2779064824b2/research/tree-partitions-pathwidth/PROOF.md)), compared the statement with the source, and passed it. It took the existence of cubic expanders and the path-removal bound for the pathwidth of trees as known facts. It checked these points.

- The cells in Lemma 6 combine to a partition, and every edge is covered.
- The counts of special vertices and the decrease of the potential function in Lemma 7.
- The disjoint separators and the condition at the root when a path-decomposition is folded.
- The choice of the column and of the window in the lower bound, also for small parameters.

The published text has SHA-256 `6882a910dca954af15c8285d99387b90e53c7b40e12a9e2c32bab92af4cdd1b3`. It differs from the text that was read in three places. The same reader then checked these changes, and passed them.

- The last paragraph of Section 4, on exact parameters, is new. The reader had suggested it.
- A second internal review, made before the merge, asked for the condition $`d\ge1`$ with the bound $`74d(k+1)`$. For $`d=0`$ the bound would be $`0`$, but width $`1`$ is needed and suffices. Theorem 1 always had this condition. It is now also stated with the answer.
- The same review pointed out that the lower bound used Lemma 8 for the case $`L=1`$, where its condition $`D\ge1`$ fails. In this case each window has only one column and no row switches inside it, so the bound holds without the lemma. The proof now says so.

Claude also ran the construction of the upper bound with a program on about 2,900 random graphs with path-decompositions. In all cases the result was a valid tree-partition, and both bounds of Theorem 1 held. The proof does not use this experiment.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- Wood proves the bounds $`4d(k+1)^2`$ and $`2k+1`$, and he shows that the pathwidth of the tree must be at least $`\lfloor k/2\rfloor`$ in general. The proof here follows his idea of folding a path-decomposition.
- Without a condition on the tree, width $`O(kd)`$ is a [theorem of Ding and Oporowski](https://doi.org/10.1002/jgt.3190200412) for treewidth $`k`$, with a proof by a referee of their paper.
- Wood showed in [2006](https://arxiv.org/pdf/math/0602507#page=5) that $`O(kd)`$ is best possible for treewidth. His example also has small pathwidth, and it covers the lower bound here if $`k\ge4`$ and $`d\ge2k`$.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered the source, the two papers that cite it in OpenAlex ([Dereniowski and Yang](https://arxiv.org/abs/2610.25578) and [Chen and Liu](https://arxiv.org/abs/2608.12723), which treats bounded tree-depth), arXiv, DataCite (which includes Zenodo and figshare), general web search, and the issues of this repository. Semantic Scholar refused the requests because of its rate limit.

**Limits.** A bounded search cannot prove that no other solution exists.
