# Sources and limits of the product argument

Checked on 27 December 2026 for https://github.com/1337isnot1337/solved-conjectures/issues/1146 .

## Question

Erdős and Hajnal ask in Problem 5, p. 21 of https://www.renyi.hu/~p_erdos/1971-28.pdf#page=5 , whether the negative pair relation at $`\aleph_{\omega+1}`$ can be proved without GCH. The zero color must omit a set of that entire size, and every positive color must omit a triangle. Equivalently, one wants countably many triangle-free graphs with no common independent set of full cardinality. A proof that the positive relation is consistent would also answer the question of provability, subject to its consistency assumptions.

This is the first successor of a singular cardinal. The known local equality $`2^{\aleph_\omega}=\aleph_{\omega+1}`$ makes enumeration of all small witnesses possible. If the continuum is at least $`\aleph_{\omega+1}`$, the first differing bit of distinct real labels works. The case with smaller continuum and failure of the local equality is the issue.

## Inputs and comparison

* Theorem 10 in https://www.renyi.hu/~p_erdos/1965-14.pdf and Theorem 0.1 and Question 0.2 in https://arxiv.org/pdf/2502.16625v2#page=2 give the classical background. The latter paper is by Shimon Garti, Yair Hayut and Saharon Shelah. Its consistency results allow failure of the local equality. They do not give a ZFC decision. The lifting argument in Section 1 uses local negative relations, and Section 2 uses filter hypotheses at the regular levels.
* The local construction in https://www.renyi.hu/~p_erdos/1971-15.pdf#page=3 is due to Erdős and Hajnal. The notes use that construction for ordinal products and prove the specific crossing property required here.
* The conditional argument in https://github.com/Svyable/erdos-1168/blob/43b7da0a56570ae92765f30bf6a604394c465c62/research/GAPPED-SCH-FAILURE.md uses shift graphs, localization and a block of three product bounds. The older material in that repository includes a signed separation criterion, restrictions on scale arrays and other sufficient conditions. The two-product criterion here uses a different local graph and characterizes the obstruction to forcing cofinal projections. No new consistency strength is claimed.
* The joint product test concerns the coordinatewise partial order. There is no inference that a sequence in a single product with the desired cofinality suffices. There is also no assertion that every possible coloring must be given by this procedure.

## Search boundary

I checked the problem and discussion at https://www.erdosproblems.com/1168 and https://www.erdosproblems.com/forum/thread/1168 . The thread linked the consistency paper and showed no submitted proof claims. I checked the statement and variant in https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1168.lean and the GCH cases at https://github.com/lefttosolve2/open-math-agents/pull/3357 and https://github.com/lefttosolve2/open-math-agents/pull/193055 . The earlier research here also records a failed approach using pure meet colorings. The positive-arrow attempt in the issue was withdrawn on 24 December.

Queries combined the problem number, author names, preprint identifier, the ordinary partition relation, singular successor, countably many triangle-free graphs, cofinal projections, ordinal products and product cofinalities. I looked for alternative formulations, later papers and public solutions through arXiv, DataCite, OpenAlex, the problem wiki and working reports, Ulam, Hexagon, Palomar, the Justin Sun Prize repository, personal repositories, OpenAI's manuscript index, MathOverflow and indexed social and research sites. OpenAlex listed no citing works for the 2025 preprint on this pass. The Semantic Scholar request was rate-limited and the Ulam problem PDF returned 404.

I checked the two campaign branches, open and closed issues and pull requests, Omega and Principia, the shared Mathlib source, and relevant title and file indexes including the AI proof catalogues. Searches of those indexes do not cover all proof text. The neighboring triple-partition and stepping-up questions concern different statements. The last branch check before the claim used main 555fcde9793f54d4903abe708f7f5a0ebd2a428a and research 1df546c09229338be37544baf8ae05fcd65ed22f.

The search did not locate a full decision. It cannot establish priority for the conditional criterion or rule out an equivalent result under different terminology.
