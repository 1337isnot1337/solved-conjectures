# Review of the proof

27 December 2026. This record covers [PROOF.md](PROOF.md). All checks were internal to the project and done by reading. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later. The proof uses no computation.

## Who checked what

Claude wrote the proof. Two OpenAI Codex sessions and another Claude session, none of which had worked on it, read it separately.

| Reader | Text read (SHA-256) | Scope | Result |
| --- | --- | --- | --- |
| Codex session 9 | `5f8909eb12b11ea2e53be46346ef5840558a8f467068e20f1b92cc111713397b` | Whole text | No gap |
| Codex session 17 | `5f8909eb12b11ea2e53be46346ef5840558a8f467068e20f1b92cc111713397b` | Whole text | No gap |
| Claude session 1 | `5f8909eb12b11ea2e53be46346ef5840558a8f467068e20f1b92cc111713397b` | Whole text | No gap |

The published text has SHA-256 `039883db52e548cf23b59d47be4a67fa47ddf92caa259e5b72a64370590d0a8a`. It differs from the text they read only in the italics of one definition in Section 1, which GitHub did not display correctly. The words and formulas are the same. The readers looked in particular at statement (2.2), the filtration at singular cardinals, the well-order of the vertices, case (c) of the clique argument, the rank recursion in Section 3 and the Lemma in Section 4. Codex session 9 noted that the edges of $`H_0`$ are defined by a condition on pairs of elements of one countable set, so they form a set. It also noted that the countably many witnesses in the clique argument can be taken of least possible rank before they are chosen. The proof uses this convention without saying so.

## The question

The target is [Problem 10.1](https://danieltsoukup.github.io/academic/norwich_handout.pdf#page=4) in D. T. Soukup's list, attributed there to L. Soukup as a personal communication. It reads: "Is it true, that for every non bipartite H without $`K_\omega`$ and every $`l\in\omega`$ there is a G with Chr(G) > H and girth bigger than l?" The list defines Chr(G) > H to mean that there is no homomorphism from G to H. It sets no bound on the size of G or H. Theorem 1 refutes the statement for each $`l\ge6`$ with one countable $`H`$, and Theorem 2 proves it for $`l\le5`$.

## Earlier work

On 27 December 2026 we looked for an answer in web search, DataCite, the listings of arXiv, public collections of AI-generated proofs, and the issues and branches of this repository. We found none. Nešetřil and Shelah, [*On the order of countable graphs*](https://arxiv.org/abs/math/0404319), study homomorphisms between infinite graphs without $`K_\omega`$ and do not consider girth. OpenAlex and the arXiv search interface were over their request limits.
