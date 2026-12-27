# Sources and exact targets

K. Bezdek, M. A. Khan, *On the covering index of convex bodies*, Aequationes Mathematicae 90 (2016), 879–903, https://doi.org/10.1007/s00010-016-0409-z , https://arxiv.org/abs/1503.03111 (version 4).

- **Definition.** $`\mathop{\mathrm{coin}}(K)=\inf\{m/(1-\gamma_m(K)):\gamma_m(K)\le1/2,\ m\in\mathbb N\}`$, where $`\gamma_m(K)`$ is the smallest $`\lambda`$ such that $`m`$ translates of $`\lambda K`$ cover $`K`$. The paper states the equivalent form as an infimum over $`0<\lambda\le1/2`$ that PROOF.md uses.
- **Problem 1.** "Either prove that coin is upper semicontinuous on $`\mathcal K^d`$ or construct a counterexample." The paper proves lower semicontinuity. The topology comes from the Banach–Mazur distance.
- **Problem 2.** "Let $`K_1,\dots,K_n`$ be $`d`$-dimensional convex bodies, for some $`d\ge2`$. Then prove (disprove) that $`\max\{\mathop{\mathrm{coin}}(K_i)\}\le\mathop{\mathrm{coin}}(K_1+\dots+K_n)`$. If this does not hold, one can try proving the following weaker lower bound" with the minimum in place of the maximum.
- **Problem 3.** "For any $`d`$-dimensional convex body $`K`$, prove or disprove that $`\mathop{\mathrm{coin}}(K)\le\mathop{\mathrm{coin}}(B^d)`$ holds."

The three problems appear again in M. A. Khan's thesis (University of Calgary, 2017) as Problems 3.3.3, 3.4.10 and 3.5.5 and in its list of unanswered questions as Problems 8.0.1 to 8.0.3. Problem 3 is repeated in K. Bezdek, M. A. Khan, *The geometry of homothetic covering and illumination*, https://arxiv.org/abs/1602.06040 , Problem 3.

Known from the first paper: $`\mathop{\mathrm{coin}}(B^2)=14`$ is the maximum in the plane, the affine regular hexagon has $`\mathop{\mathrm{coin}}=12`$, $`\mathop{\mathrm{coin}}(B^2\oplus\ell)=28`$ for a segment $`\ell`$, and $`\mathop{\mathrm{coin}}(B^d)=O(2^dd^{3/2}\ln d)`$ by a covering theorem of Verger-Gaugry. PROOF.md proves what it needs of this again, with explicit constants.

# Search for earlier answers

Done on 27 December 2026.

- This repository, both branches and all issues.
- The full text of `aadrianvv/kiwi-math-slopdrop` with its archive and branches, and the other catalogues in the shared index, including `wispiANt/lean-proofs`. No match on the covering index.
- arXiv listings for the covering index, covering functionals, homothetic covering and illumination of convex bodies up to December 2026. The papers with related titles that were opened (arXiv 2111.07323, 2404.00547, 2609.23913, 2611.32334) do not treat these problems.
- DataCite, including Zenodo, and general web searches.
- Crossref counts three citing papers and OpenAlex eight. Neither list could be obtained: OpenAlex had reached its daily limit and Semantic Scholar refused the request. This check is still to be done.

No earlier answer was found. That is not a proof that none exists.
