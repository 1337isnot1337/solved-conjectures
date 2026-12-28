# Review of the proof

**28 December comparison.** A [separate December argument by Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a4cbb1e03f41e2f576befcc6c93e6b2a329a2589/problems/thin-group-partitions/paper/ThinGroupSharpCH.md) gives an upper bound of $`2n-1`$ pieces in ZFC and shows sharpness under CH. Our negative answer to the proposed $`n`$-piece bound uses ZFC alone. These claims are compatible. We draw no priority conclusion from the same-day dates.

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Who checked what

Claude wrote the proof. Another Claude session, which had not worked on it, read the whole text with SHA-256 `74b0f4542692b918acb1d454a543ee36f1f58d29daad4d9fdffe52970273a78f` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/8d8ac314b716f5e9bcda6618141393294575a01d/research/thin-subsets-aleph-one/PROOF.md)) and found no gap. The published text differs only in the line breaks of one displayed formula. It checked these points line by line.

- The recursion in Lemma 2.1 and the free generators of the groups $`A_\eta`$ and $`B_\eta`$.
- Both consequences of Britton's lemma, including the case of equal stable letters.
- All four cases of Proposition 3.2 and every pair of sets in Corollary 3.3.
- The count in Lemma 4.1 and both countability steps in Proposition 4.2.

It also compared the definitions and the question with the source.

A [small program](https://github.com/1337isnot1337/solved-conjectures/blob/8d8ac314b716f5e9bcda6618141393294575a01d/research/thin-subsets-aleph-one/check_thin.py) builds the set for 5, 7 and 9 indices in place of $`\omega_1`$. It found no exception to the list in Proposition 3.2 or to the intersections in Corollary 3.3. This is a test of the case analysis and not a part of the proof.

## The question

The target is [Problem 6.10](https://arxiv.org/pdf/2004.01979v5#page=17) of Banakh and Protasov, *Set-Theoretical Problems in Asymptology*: "Let $`G`$ be a group of cardinality $`\aleph_1`$ endowed with the finitary coarse group structure. Can every $`n`$-thin subset of $`G`$ be partitioned into $`n`$ thin subsets? This is so if $`G`$ is Abelian."

The abelian case is [Theorem 4.4 of Protasov and Slobodianiuk](https://doi.org/10.4995/agt.2015.3584). Its proof uses that left and right cosets agree, so it does not conflict with the example here, which is not abelian.

## Earlier work

We found no earlier answer. On 27 December 2026 we searched arXiv, the 17 papers that cite [*Thin subsets of groups*](https://arxiv.org/abs/1308.1497) and the four that cite the problem list in Semantic Scholar, Crossref, DataCite with Zenodo, web search, public GitHub issues and commits, the open problem records of topology-by-example, Hexagon, Palomar, the OpenAI manuscript index, open-math-agents, unsolved-science, the Omega repository, Principia Math and the kiwi collection. The survey [*Partitions of groups*](https://arxiv.org/abs/1409.1597) asks the question for abelian groups only (Question 9.2), which is the case with a positive answer.

**Limits.** OpenAlex was over its request limit and was not searched. A bounded search cannot prove that no other solution exists.
