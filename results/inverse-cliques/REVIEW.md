# Review and sources for inverses of cliques in Cayley graphs

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3553)

## Exact target

[Problem 20, "Cliques and cocliques in Cayley graphs", on Peter J. Cameron's problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html). The setting is a primitive permutation group $`G`$ with a regular subgroup $`H`$ that acts on itself by right multiplication, a $`G`$-invariant graph that is not complete or null, a clique $`A`$ and an independent set $`B`$ with $`|A|\cdot|B|=|H|`$. The question is:

> Is it true that $`A^{-1}`$ is also a clique?

The [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-cliques/PROOF.md) answers this in the negative with two infinite families.

**Not claimed.** Cameron adds that a positive answer would resolve a problem in synchronization theory. That problem is in Section 3.2 of [Bray, Cai, Cameron, Spiga and Zhang, *The Hall–Paige conjecture, and synchronization for affine and diagonal groups*](https://arxiv.org/pdf/1811.12671#page=12): is a permutation group with a regular subgroup synchronizing if and only if it is separating? The negative answer to Problem 20 does not decide it. Both groups in the proof contain an abelian regular subgroup, and Corollary 3.3 of that paper shows that the two properties are equivalent for them.

## Proof review

An OpenAI Codex session that took no part in the work read the whole proof and passed it (SHA-256 `258bc2a345ddadf9e2f8b7e13d0f9394e476644756bc3dd3613134ada09985de`). It asked for one change of wording in the last paragraph, which now says that we do not answer the question of Bray and coauthors instead of saying that it stays open. The page has SHA-256 `5c3471a832342181efedc9176519db763d116e149b495ed4e0aa6f7f31250f8c` after this change. The review covered these points.

- The order of composition in $`H`$, the inverse of an element, and the two points of $`A^{-1}`$ that are not adjacent, in both families.
- The second independent set in the grid and the repeated product.
- The argument that the affine group is primitive.
- The criterion for an affine primitive group to be basic in [Araújo, Cameron and Steinberg](https://arxiv.org/pdf/1511.03184#page=17), and the comparison of orbit sizes.
- The wording of Problem 20 and of the related question at the source.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-cliques/check_exact.py) builds the group $`H`$, the graph and the sets for the grids with $`n=4,6,8`$ and for the $`2\times2`$ matrices over $`\mathbb F_4`$. It checks that $`H`$ is a regular non-abelian group of automorphisms of the graph, that $`A`$ is a clique, that $`B`$ is an independent set with $`|A|\cdot|B|=|H|`$, and that $`A^{-1}`$ is not a clique. For the grids it also checks that the second independent set gives fewer than $`|H|`$ products. It does not check that the groups are primitive or basic. We changed the adjacency rule, the set $`B`$ and the definition of $`H`$, one at a time. Each change made the script fail, both normally and under `python3 -O`. The reviewing session did not run the script.

## Earlier work

- The fact that $`A^{-1}`$ is a clique when $`G`$ contains both the left and the right multiplications by $`H`$ is due to [Bray and coauthors](https://arxiv.org/pdf/1811.12671#page=12). Cameron's [survey of September 2026](https://arxiv.org/pdf/2609.12811#page=10) also gives this criterion.
- The two graphs are standard. They are the square grid graph and the bilinear forms graph of $`2\times2`$ matrices.

## Search for earlier resolutions

The author and the reviewing session searched separately on 27 December 2026. The searches covered Cameron's problem page, his survey of September 2026, the 2018 paper and papers that mention it, web searches with several phrasings, DataCite including Zenodo, GitHub code search for the paper and for the title of the problem, public collections of recent AI-assisted results, and the issues of this repository. They found no earlier answer.

**Limits.** A bounded search cannot prove that no other solution exists.
