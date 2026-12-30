# Review and sources for faithful universal graphs without a complete minor

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3548)

## Exact target

Paul Bastide, Louis Esperet, Carla Groenland, Claire Hilaire, Clément Rambaud and Alexandra Wesolek, *Faithful universal graphs for minor-closed classes*, [arXiv 2504.19582](https://arxiv.org/abs/2504.19582). [Problem 6.3 on page 27](https://arxiv.org/pdf/2504.19582#page=27) asks for an absolute constant $`c`$ such that for every integer $`t`$ the class of $`K_t`$-minor-free graphs has faithful subgraph-universal graphs of order $`2^{cn}`$. Version 4 of the paper still lists the problem.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/faithful-universal-graphs/PROOF.md) shows that there is no such constant. Theorem 1 is enough for this. Theorem 2 gives the growth of the exponent in $`t`$ up to a power of $`\log t`$. The right power of $`\log t`$ is not determined.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `fba6907341adf8e4cafd4a167160a6864a9d8d09dff7b474133a9a4733707f3e` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/dfa9cb332a4421b2fcef03090df332bcacfea73b/research/faithful-universal-graphs/PROOF.md)). It passed Theorem 1 and Theorem 2 in two separate readings. It checked these points.

- Theorem 1 against the wording of Problem 6.3, both cases of the claim, and the count of the possible ends.
- The union bound in Lemma 3 and the matchings in Lemma 4.
- Both uses of Menger's theorem in Lemma 5, with paths of length zero allowed, and the list of the $`t`$ branch sets.
- The order of the cliques in Lemma 6, and the count of the words in Section 5.
- The recursion and the constants in Lemma 7.

The reader used the bound for the number of edges of $`K_t`$-minor-free graphs and the separator theorem as cited, without a new proof. The text here is the reviewed text. The [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/faithful-universal-graphs/check.py) of the claim for $`t=4`$ and of the two minor constructions passed. The proof does not depend on them. This is an internal mathematical review by an AI system. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) afterwards.

## Earlier work

- Bastide and coauthors prove that the order is exponential in $`n`$ for every fixed $`t\ge4`$, with lower bounds that become weaker as $`t`$ grows. They also prove a bound of the form $`k^{(n-2k-2)/2}`$ under the stronger condition that the universal graph has treewidth at most $`k`$.
- The upper bound uses the known count of $`K_t`$-minor-free graphs, with the dependence on $`t`$ worked out here.

## Search for earlier resolutions

Claude and a separate Claude session each searched for an earlier answer and found none. The searches covered versions 3 and 4 of the source, the titles of the three papers that Semantic Scholar lists as citing it, arXiv, DataCite (which includes Zenodo and figshare), general web search, several public collections of AI-written proofs, and the issues of this repository. A [later paper on induced-universal graphs](https://arxiv.org/abs/2508.11585) does not treat faithful universal graphs.

**Limits.** GitHub code search was rate limited. A bounded search cannot prove that no other solution exists.
