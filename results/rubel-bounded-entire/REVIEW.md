# Review and sources for Rubel’s question on entire functions bounded on a set and bounded away from zero off it

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3351)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 2.54, by L. A. Rubel. The proof quotes the question in full. The 2018 update reports no progress. It missed [Sakari Toppila, Theorem 2 (1983)](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1), *Solutions of problems of Miller and Rubel*, Ann. Acad. Sci. Fenn. Ser. A I Math. 8, 369–370.

Toppila states Problem 2.54 as Problem A. For the union of the positive real axis with unit discs centered at $`e^{4k}`$, $`k=1,2,\ldots`$, his Theorem 2 gives two separate transcendental witnesses and proves that every entire function satisfying both bounds is constant. This includes the full conclusion of the present note. The two constructions differ in the sets used. The 2026 reviews below concern the sector example.

## Proof review

Three Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read the [version before the publication edit](https://github.com/1337isnot1337/solved-conjectures/blob/3c632a9e24c9fb9321a3ccf18c1d5a5108907ee0/results/rubel-bounded-entire/PROOF.md) (Git blob `8d7c3e520570c6d97642d2a1a001a7a5456e5e78`). A Codex reviewer later expanded only the second remark, citing the sectorial asymptotics and moving any zeros on the boundary rays as well as those in the open sector. The theorem and its proof are unchanged. The three readings predate that edit.

The three readers checked the following points.

- Section 1: that $`E`$ is closed, the bound for $`e^zP(z)`$ on the sector and on the discs, and the lower bound for the product $`g`$.
- Step 1: Jensen’s formula on the circle around $`x_n`$, that the scaled discs do not meet the two fixed domains, and the two uses of Harnack’s inequality.
- Step 2: the minimum principle on the discs without zeros, the conformal map to the half-plane, the representation of nonnegative harmonic functions there, and the conclusion that $`k=0`$.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

Searches on 27 December 2026 covered arXiv, DataCite and Zenodo, Hexagon, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to the question. This is a bounded search and does not rule out unindexed work.
