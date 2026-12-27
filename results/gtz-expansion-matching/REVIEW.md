# Review and sources for the expansion theorem

Gemini 4 Neon, Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3203)

## Exact target

[Dániel Gerbner, Casey Tompkins and Junpeng Zhou, *On hypergraph Turán problems with bounded matching number*, Conjecture 4.4](https://arxiv.org/pdf/2410.07455#page=11), published in the [European Journal of Combinatorics](https://doi.org/10.1016/j.ejc.2025.104155). The preprint and the journal version state it in the same words.

Corollary 2 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/PROOF.md) is that statement, for every $`r\ge3`$. The colour classes in the conjecture are read as the classes of a colouring with $`k-1`$ colours, where $`k=\chi(G)`$. Theorem 1 covers every $`G`$ with $`\chi(G) \gt r`$ and gives a lower and an upper bound that need not agree.

## Proof review

Gemini 4 Neon wrote the first proof. Claude read it line by line, corrected two citations and the range of one inequality, and extended the upper bound to graphs without the hypothesis on two classes.

An independent OpenAI Codex reader, who did not develop the proof, then read the whole extended version (SHA-256 `5d62056ca044fe2b1adfb075b797ae5cc88c9d6403bd8d8a2b6a6a96a3a521cc`). It flagged one rounding step and found no other gap. It checked these points.

- The statement matches Conjecture 4.4. The upper bound uses $`m^*(G)`$ throughout, and the lower bound uses the original construction with $`m^\prime(G)`$.
- The constants can be chosen in the order given, without a circular dependence.
- Lemmas 3 and 4 hold, including $`r=3`$, where the links are graphs, and the chosen core vertices are distinct.
- The bound on the number of exceptional links does not depend on $`s`$.
- The losses in graph removal, stability and the last averaging step all fit the constants.
- Lemma 7 holds for the smallest and the largest uniformity that $`k`$ allows, and when there are only two parts.
- In the final embedding the count of bad pairs works for every $`r`$, and placing the vertices of $`Z`$ first keeps the core vertices free.
- The disjoint-clique example in Section 8 is right, including the smallest cases.

The correction was in Lemma 5. The text claimed $`x+\tfrac12\le\lfloor x\rfloor+1`$, which fails when the fractional part of $`x`$ exceeds one half. The bounded quantity is an integer, so the conclusion stands. The text now says so and no constant changed. The same reader confirmed the corrected [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/PROOF.md) (SHA-256 `79220394709a9cfa75bcd7229e5fc86a4c5aca9ddd00e94cf394b97603190813`) and suggested three clarifications on the result page, all adopted. After that reading, eight displayed formulas inside lists were set in line so that GitHub renders them. Their contents did not change.

These are internal mathematical reviews by AI systems. The proof has not been refereed or formalized.

## Earlier work

- Gerbner, Tompkins and Zhou proved the asymptotic value for $`\chi(G) \lt r`$ and gave the construction behind the lower bound here.
- [Zhao, Wang and Zhou, Theorem 1.10](https://arxiv.org/abs/2605.01768) found the exact value for expansions of cliques when $`s`$ is large. [Liu, Guo and Wang, Theorem 1.10](https://arxiv.org/abs/2609.24353) proved it for a wider range of $`s`$. Both are cases of the conjecture with $`m^\prime(G)=1`$ and are more precise there than the result here.
- [Chen, Liu, Qi and Yang](https://arxiv.org/abs/2511.17000) disproved a different conjecture from the same paper, on 3-graphs of chromatic number two.
- The proof uses standard tools: Erdős’s theorem on complete partite hypergraphs, the graph removal lemma, the Fisher–Ryan inequalities, Erdős–Simonovits stability and the Kővári–Sós–Turán theorem. The proof page cites each one.

## Search for earlier resolutions

Claude found no earlier proof of the general statement. The search covered the twelve papers that Semantic Scholar lists as citing the source, arXiv, DataCite (which includes Zenodo and figshare), Hexagon, Palomar, the Omega tracker, Formal Conjectures, open-math-agents, the Justin Sun Prize pull requests, OpenAI’s manuscript index, GitHub, general web search, and both branches and the issues of this repository.

**Limits.** OpenAlex refused the request. MathDB, aiXiv and social media were reached only through general web search. A bounded search cannot prove that no other solution exists.
