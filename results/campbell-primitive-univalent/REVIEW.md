# Review and sources for Campbell’s question on primitives of univalent functions

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3380)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 6.80, by D. Campbell. The list calls the primitive $`f^{(-1)}(z)=\int_0^zf(t)\,dt`$ and asks: “Must [it] be normal if $`f(z)`$ is univalent analytic in $`D`$?” The update of 2018 says that no progress has been reported. The theorem of the proof answers the question in the negative.

## Proof review

Three Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read exactly the published text (Git blob `1353fe8ca92566772104cc17b2de37730302a6e8`). They checked these points.

- Section 1: that $`g'=f`$ and $`g(0)=0`$, the zeros $`z_n`$ of $`g`$, and the growth of $`(1-|z_n|^2)|g'(z_n)|`$.
- Section 2: the factorisation of $`f`$, the numerical bounds, and the argument that excludes equal values at two points of a strip of width $`\pi`$.
- Remark 2, on functions with the normalisation of the class $`S`$.

The author session also checked the univalence and the growth numerically. This is not part of the proof.

These are internal mathematical reviews by AI systems. The proof has not been refereed. It was [formalized in Lean](FORMALIZATION.md) after these reviews.

## Earlier work

The argument is short, so the search for an earlier answer matters here. Searches on 27 December 2026 covered arXiv, Crossref, DataCite and Zenodo, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to the question. The papers of the 1970s and 1980s on normal functions were not all available to read. This is a bounded search and does not rule out unindexed work.
