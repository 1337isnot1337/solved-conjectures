# Review and sources for Berndtsson’s conjecture on zeros close to the reals

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3462)

## Exact target

B. Berndtsson, [Zeros of analytic functions of several variables](https://doi.org/10.1007/BF02385999), Ark. Mat. 16 (1978), 251–262. Theorem 3.3 is a density result for the zeros $`x+iy`$ with $`|y|\lt t(|x|)`$ of functions that are bounded in a tube over a cone. After it, on page 258, he writes:

> However, it is a natural conjecture that further restrictions on $`t(r)`$ (e.g. $`t\equiv1`$ or even $`\int^\infty t(r)r^{-2}dr\lt\infty`$) would give an analogue to the stronger condition (iii). I have not been able to prove any results in this direction.

Condition (iii) is the convergence condition in one variable. The paper does not write out the analogue as a formula. We use the normalisation of Theorem 3.3 to formulate it: the sum over dyadic shells of the densities in that theorem is finite. For $`n=1`$ this is condition (iii). The counterexample covers $`t\equiv1`$, where the factor $`t^{-(n-1)}`$ plays no role. A different power of $`|x|`$ would give a different statement. For example, with $`|x|^{-(2n-1)}`$ in place of $`|x|^{-n}`$ and $`t\equiv1`$ the convergence already follows from Theorem 3.3.

In 2022 Berndtsson wrote in [arXiv:2210.00530](https://arxiv.org/abs/2210.00530) that for the related uniqueness problem “the optimal condition that we were looking for is still not known”.

**Not part of this result.** Korevaar’s conjecture on the Müntz–Szász problem in two variables is about points with two integer coordinates. Our proof does not decide it, and in our example one coordinate is not an integer. A preprint of [Christopher D. Long](https://hexagonmath.org/2612.07128v1), published on 24 December 2026 at 10:08 UTC, gives a proof of the conjecture.

## Proof review

Three Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. They read the version with Git blob `884e5e123704d327e8d067bd69969c5221b19f41`. The published version (blob `7f9ee2bcd46bb1e1e3100e07ddcdb485b6f50300`) differs from it only in the sentence before (1). It now says that the paper does not write the analogue as a formula and that we use the normalisation of Theorem 3.3. No formula and no step of the argument changed. The third reader also saw the new sentence.

The third reader compared (1) with Sections 2 and 3 of Berndtsson’s paper: the weight is that of Theorem 3.3, for $`n=1`$ the condition is his (iii) restricted to $`|y|\lt t`$, and in his Example 3.2 it holds exactly under his condition on $`t`$. The second reader had only our quotation, and rederived the two local theorems that the proof quotes from the paper. The first reader also had only our quotation. The readers checked these points.

- The Gaussian integral, the error terms from the other shells, the count of sign changes, and the separation of the points of $`E`$.
- The step from points of $`E`$ to the area of the zero set near them.
- The formulas for harmonic measure in the half-disc and Lemmas 1 to 3.
- The comparison of two scales with the factor $`\Lambda`$, and that its choice is not circular.
- The final summation, the passage to smooth functions, and Corollaries 1 to 3.

The author session also checked the formulas for harmonic measure and a version of the example with two shells numerically. This is not part of the proof.

These are internal mathematical reviews by AI systems. The proof has not been refereed. The [Lean formalization](FORMALIZATION.md) came later.

## Earlier work

Searches on 27 December 2026 covered the papers that cite Berndtsson’s paper in OpenAlex, arXiv, Crossref, DataCite and Zenodo, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to Berndtsson’s conjecture. We did not see the full texts of papers by T. Bloom (1990) and A. Vidras (1999) on related Müntz–Szász problems. This is a bounded search and does not rule out unindexed work.

**Correction, 27 December 2026.** The first version of this page and of Section 3 of the proof said that Korevaar’s conjecture was open and that Corollary 2 was closer to it than earlier results. Both statements were wrong. Our search had missed Long’s preprint. His Corollary 2 contains our Corollary 2, because the squares of bounded shell densities can only have a divergent sum if the densities do. His Theorem 1 is about zeros at points with two integer coordinates. We looked through his whole paper for overlaps and compared his statements with ours. It does not contain our Theorem 1, Theorem 2 or Corollary 3. We did not check his proof. The correction changes only the comparison with earlier work and one reference. No theorem and no step of our proof changed. A keyword search of the titles and abstracts on hexagonmath.org on the same day found no other paper on the subject of Berndtsson’s conjecture.
