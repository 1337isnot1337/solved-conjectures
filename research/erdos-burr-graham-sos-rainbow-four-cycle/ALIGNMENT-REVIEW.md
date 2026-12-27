# Scope and review of the two-matching obstruction

The [problem of Burr, Erdős, Graham and Sós](https://www.renyi.hu/~p_erdos/1989-10.pdf#page=11) asks about positive-density graphs with a linear number of colors and every four-cycle rainbow. See [Erdős 810](https://www.erdosproblems.com/810) and [issue 879](https://github.com/1337isnot1337/solved-conjectures/issues/879).

[Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005), *Discrete Mathematics* 349 (2026), 115005, study a test case in which all the colors are perfect matchings in a regular bipartite graph. They ask whether the minimum part size for degree $d$ is superlinear in $d$. The [published abstract](https://www.sciencedirect.com/science/article/pii/S0012365X26000294), also [indexed with its formulas](https://www.booksci.cn/literature/145980014.htm), gives the lower bound $2d-1$ for even $d$, with equality confined to incidence graphs of symmetric designs. It gives $2d+1$ for odd $d$ and more precise information in small degrees. In particular it gives $f(4)=8$ and $12\le f(6)\le14$.

[The argument here](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-burr-graham-sos-rainbow-four-cycle/ALIGNMENTS.md) rules out the even-degree equality for every $d\ge4$. The new step is a restriction on the relative permutation of two cross-free perfect matchings in the design. We include the elementary reduction to the design condition to make the argument self-contained. The conclusion is a finite-parameter obstruction. No superlinear estimate or answer for arbitrary colorings follows.

## Prior work

The [earlier source review](https://github.com/1337isnot1337/solved-conjectures/blob/e7f1e19c770ab8c5c2ae04629c0ee4c73be92ab1/results/erdos-810-typical-latin/RANDOM-LATIN-AUDIT.md) and [prior handoff](https://github.com/1337isnot1337/solved-conjectures/issues/879#issuecomment-7650508021) distinguish the typical-square, product and translation-invariant cases. The two-matching argument uses no commutation assumption. The older [relationship between doubly regular tournaments and skew Hadamard matrices](https://doi.org/10.1016/0097-3165(72)90098-2) is relevant to the matrix identities for one matching.

On 27 December 2026 UTC I checked both repository catalogues, the earlier proofs and issue discussion, GitHub issues and PRs, and indexed literature under the paper title, identifier and authors, nearly induced matchings, perfect B-colorings, cross-free matchings, equality in the design bound, skew Hadamard matrices, permutations of their columns and doubly regular tournaments. I found no previous exclusion of equality in general even degree. The search was bounded and the 2026 comparison used the published abstract. I did not verify the entire article.

## Independent reading

Two separate OpenAI Codex sessions, 10 and 18, independently read the complete argument with SHA-256 digest `add460e3e5493b5ab39462b9ed9eaf2b767faf0245b5cc375de1ba0dc1324b0f`. Each checked the design identity, alignment of the two permutations, nondegeneracy of the restricted alternating form over the complex numbers, the algebraic integer step and the descent from multiplicities to cycle counts. Neither reported a mathematical gap. These were written reviews, without a separate priority check. The proof uses no numerical computation and has no Lean verification.
