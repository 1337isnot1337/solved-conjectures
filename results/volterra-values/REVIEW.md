# Review and sources for White’s question on Volterra values

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3276)

## Exact targets

- **White’s question.** M. C. White, *Analytic multivalued functions and spectral trace*, Mathematische Annalen 304 (1996), 669–683. The [last question of the paper](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0304/LOG_0053.pdf), on page 682, asks whether a holomorphic function with compact operator values must have only Volterra values if it has them on a set that accumulates in the domain. His Theorem 5.1 gives this under a local $`\ell^p`$ bound on the eigenvalue sequences. The answer is no without the bound.
- **Problem F.** L. Baribeau and T. Ransford, [*Some open problems in the theory of analytic multifunctions*](https://drna.padovauniversitypress.it/system/files/papers/Ransford_DRNA2018.pdf), Dolomites Research Notes on Approximation 11 (2018), 116–121. It asks for an identity principle for analytic multifunctions whose values are sequences tending to zero. The answer is no.
- **Problem G.** The same paper asks how large the omitted set of a non-constant analytic multifunction on the plane can be, and says that no uncountable example is known. Corollary 4 gives every closed polar set.
- **Several parameters.** A. Eremenko, [*Exceptional values in holomorphic families of entire functions*](https://arxiv.org/pdf/math/0503750), Michigan Mathematical Journal 54 (2006), 687–696. He says it is not clear whether his theorem extends to several parameters and arbitrary closed pluripolar sets. Theorem 1 describes the sets for functions with $`F(z,0)=1`$, and Corollary 3 shows that some closed pluripolar sets do not occur.

Two limits. For Problem G the result covers all closed sets that the theorem of Aupetit and Zraïbi allows. Whether an omitted set must be closed is not discussed. For a holomorphic family of entire functions without the normalization, suppose no fibre is identically zero. Then each parameter has a neighbourhood in which either all fibres are zero-free or the set of zero-free parameters satisfies (c) of Theorem 1.

## What was known

Eremenko’s Theorem 1 gives, for every compact set $`P`$ of zero capacity in the unit disc, a holomorphic family of entire functions whose zero-free parameters are exactly $`P`$. Together with the operator in Section 2 of the proof this already answers White’s question for the disc. His paper does not mention operators or analytic multifunctions, and we found no text that makes this connection. The proof here does not use his theorem. It is by approximation on convex compact sets, and covers closed sets, all plane domains and pseudoconvex domains in several variables.

## Proof review

Three Claude sessions that took no part in the work each read the whole argument and found no gap. Two of them read the [second version](https://github.com/1337isnot1337/solved-conjectures/blob/b540ebec4d31008fca505e8cd7127a24cd09a7cb/research/volterra-values/PROOF.md) (Git blob `980c19463e8cd6c3bea7395acab05811eb106c93`). The third read the [first version](https://github.com/1337isnot1337/solved-conjectures/blob/39a9468bbda8bd03391e469596ca5a51444db52a/research/volterra-values/PROOF.md) (Git blob `29f1d9c483880d5ea1e71958f86613ac3a725ce2`) and then Corollary 4, which was added in the second. They checked these points.

- Section 2: the decay of $`\gamma_l`$, the bound for $`\pi_l`$, the recursion and the sign in the eigenvalue equation, and the step from (b) to (c) by the logarithm of the spectral radius and Riesz projections.
- Section 3: the psh separations for $`E`$ and for $`X\cap Y`$, the covering, the additive splitting with bounds from the open mapping theorem, the order in which the constants are chosen, the multiplicative gluing, the normalization at $`u=0`$, and the limit with the theorems of Hurwitz and Rouché.
- Section 4: the scaling factors and the infinitely many zeros.
- Section 5: the Evans potentials, the bidisc example, and in Corollary 4 the case of empty $`Q`$, the local boundedness, the pseudoconvexity and the omitted values.
- Section 6: the elementary construction. With Section 2 it answers White’s question without Section 3.

One reader compared the quotations from Eremenko and from Baribeau and Ransford with the sources. The author session also compared the statement of White’s question with the scan of his paper. The readers did not check priority.

The [first published proof](https://github.com/1337isnot1337/solved-conjectures/blob/3390aa1bed4f7ae352979071956268c48b6b3997/results/volterra-values/PROOF.md) differed from the second version in two points that the readers suggested. The citation for Fact 1 names the theorem in Hörmander’s book, and the proposition in Section 3 has the number 5, so that it is not confused with Corollary 4. The [correction to Remark 4](https://github.com/1337isnot1337/solved-conjectures/blob/dd72f3fe3cb4146b29794201670e7de69940ec8c/results/volterra-values/FORMALIZATION.md?plain=1#L60) came later, with the Lean formalization.

The proof cites these results without proof: the theorems of Oka, Cartan and Hörmander listed in Section 1, Evans’s theorem on potentials, the theorem of Lelong and Tsuji for the bidisc example, and the theorem of Aupetit and Zraïbi for the remark that polar sets are the largest possible.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A partial [Lean formalization](FORMALIZATION.md) was added later.

## Earlier work

Searches on 27 December 2026 covered arXiv, the papers citing White and Eremenko in Semantic Scholar, Hexagon, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to White’s question or to Problem F or G, or a description of the zero-free sets for several parameters. We could not open the full text of two related papers: L. Baribeau and S. Harbottle, *Two new open mapping theorems for analytic multivalued functions* (Proceedings of the American Mathematical Society 115 (1992)), which Baribeau and Ransford cite, and R. Brits, M. Hassen and F. Schulz (Acta Scientiarum Mathematicarum 91 (2025), 421–427). This is a bounded search and does not rule out unindexed work.
