# Review and sources for Farkas–Révész on sums of periodic functions on abelian groups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3620)

## Exact target

B. Farkas and Sz. Gy. Révész, [The periodic decomposition problem](https://arxiv.org/abs/1312.3798) (2013), in Theory and Applications of Difference Equations and Discrete Dynamical Systems, [Springer 2014](https://doi.org/10.1007/978-3-662-44140-4_8), Problem 5.4:

> Does the space $`BC(A)`$ of bounded and continuous functions, where $`A`$ is a locally compact Abelian group, has the decomposition property with respect to translations? If $`A`$ is compact or discrete or $`A=\mathbb R`$, this is so by the previous results. What about $`A=\mathbb R^2`$?

The decomposition property says that for all $`n`$ and all $`a_1,\dots,a_n\in A`$ every $`f\in BC(A)`$ with $`\Delta_{a_1}\cdots\Delta_{a_n}f=0`$ is a sum of functions $`f_j\in BC(A)`$ with period $`a_j`$.

**What is answered.** The question asks whether every group has the property, and names the plane. The plane does not have it, already for two translations. Theorem 2 finds all groups that have the property for two translations. Theorem 8 finds all groups that have it for every number of translations, and shows that three translations decide this. So the question is answered for every locally compact abelian group.

## Proof review

Three Claude sessions that took no part in the work read the argument by hand on 27 December 2026. Two of them read the whole published version, and one read Sections 1 to 3. None found a gap.

- The first reader read an earlier version with Git blob [`162db8b2d75481fb267359329aab6f382930a069`](https://github.com/1337isnot1337/solved-conjectures/blob/c4ce610431d180fd6c10b7c045587c9d182e2de9/research/periodic-decomposition-abelian-groups/PROOF.md), which treats two translations. Its Sections 1 to 3 are the same in the published version.
- The second and the third reader read the published version, Git blob [`730ec1e670486a8b852238f2ac2a13872bda4085`](https://github.com/1337isnot1337/solved-conjectures/blob/4b1e5db6753a3c140d290fc7ae2cc40d74f903ee/research/periodic-decomposition-abelian-groups/PROOF.md).

The points checked are these.

- Theorem 1 and the construction of the function on the plane.
- Lemmas 4 to 7: the partition of unity on $`A/H`$, the envelopes, the dual group argument, and the cluster point argument at the end of Section 3.
- Lemma 9: the lifting through $`\ell^1`$, the weak* continuous projection and the net argument.
- Proposition 11: the averages, the bound $`4\|f\|`$ and the case of commensurable translations.
- Lemma 12 and Propositions 13 and 14: density of half orbits, the bounds for the function $`S`$, and the periodic functions $`p_n`$.
- Theorem 8: the two properties used for the cosets, with the uniform constant from the open mapping theorem.

The first reader compared the quoted problem with the text of the survey on arXiv. No reader checked the results of the survey and of Hewitt and Ross that we only cite.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) afterwards.

## Earlier work

We looked for earlier answers on 27 December 2026 in these places.

- Works that cite the survey, Farkas’s note [arXiv:1401.1226](https://arxiv.org/abs/1401.1226) or the paper of Kadets and Shumyatskiy, as listed by Semantic Scholar, Crossref and OpenCitations. Of the 2023 paper “Sums and products of periodic functions” we saw only the title.
- arXiv, DataCite with Zenodo, and web searches.
- Hexagon, the public Kiwi collection with all its branches, the Left to Solve index and this collection.
- GitHub code search for “Kadets Shumyatskiy”, “periodic decomposition problem” and “Farkas Révész periodic decomposition” (no hits), and issues and pull requests on GitHub.

None gave an answer. This is a bounded search and does not rule out unindexed work. We did not see the full text of the paper of Kadets and Shumyatskiy (2001) and quote its theorem from the survey.
