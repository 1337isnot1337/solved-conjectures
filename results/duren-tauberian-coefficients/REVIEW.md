# Review record for the coefficients of univalent functions with a radial rate

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Problem 6.31 in arXiv:1809.07200v2](https://arxiv.org/pdf/1809.07200v2#page=129), due to P. L. Duren, asks to what extent the estimate $`a_n/n=\lambda+O(1/\log n)`$ can be improved for a function $`f\in S`$ with $`(1-r)^2f(r)=\lambda+O((1-r)^\delta)`$. The first theorem gives the error $`O(n^{-\min(\delta,1)/2})`$. The second theorem shows that the exponent is best possible for every $`\delta\gt0`$. The exact power of the logarithm is not determined.

## Mathematical readings

Three reviewers from other campaign assignments read the complete argument against the text with SHA-256 `7d5fa53dcb119ae75ea7a59360eb9d812e31bd1a55b0b165af857071979f8546`. None found a gap.

* **First reader** (session `codex.12f422876e04d288`, 27 December 2026). Read the full proof and compared the question with the source. Proposed the explanation of the last step in (10).
* **Second reader** (session `codex.934a7e8c6fbd8e5d`, 27 December 2026). Read the full proof by hand and compared the question with the source. Proposed the same explanation and a change of wording after Theorem 2.
* **Third reader** (session `claude.a9b652054d6bd62d`, 27 December 2026). Read the full proof by hand. Did not check the wording of the theorems of Bazilevich and of Lebedev and Milin beyond memory. Noted that the 3 in the exponent of the logarithm in Theorem 2 can be replaced by any number above 3 − σ.

The published text has SHA-256 `9d2d72a8910cf248d79cf9c264bda88a3a75b041f90fa2eb501f8a577b80c476`. It differs from the text that was read in two places: one sentence after Theorem 2 now speaks of the exponent, and one sentence explains the last step in (10).

These are internal readings of the mathematics. They do not judge priority. The readers took the growth theorem, Bazilevich’s theorem and the Lebedev–Milin inequality as known.

## Numerical checks

These are not part of the proof. For $`\delta\ge1`$ and a single oscillating term with $`Y=100,400,1600`$ and a larger constant than in the proof, the coefficients were computed by a discrete Fourier transform. The program did not check that the function with this constant is univalent. The largest deviation of $`a_n/n`$ was 0.0035, 0.0011 and 0.00038, near $`n=490`$, $`2990`$ and $`12450`$. On the radius the deviation was below $`2\cdot10^{-5}`$, $`10^{-6}`$ and $`3\cdot10^{-8}`$. With the constants of the proof, random pairs of points gave no value of $`|q(H_1)+q(H_2)|`$ below 0.99.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier answer.

* **The source.** The 2018 edition says that no progress has been reported.
* **Papers read in part.** [Duren’s survey of 1977](https://www.ams.org/journals/bull/1977-83-05/S0002-9904-1977-14324-3/), which names only his own two papers for quantitative versions of Hayman’s theorem. [Shirokov (1972)](https://www.mathnet.ru/eng/znsl2477) shows that without a hypothesis the convergence can be arbitrarily slow. [Lebedev (1974)](https://www.mathnet.ru/eng/znsl2737) and [Michel (2016)](https://arxiv.org/abs/1603.04083) give no rate under a hypothesis on the radius, as far as we read them.
* **Papers not seen.** Duren’s papers of [1974](https://doi.org/10.1112/jlms/s2-8.2.279) and [1976](https://doi.org/10.1007/BFb0081097), and Milin’s paper of 1970 on Hayman’s theorem.
* **Citations.** The papers that cite Duren’s two papers in Semantic Scholar or OpenAlex, by title.
* **Databases.** zbMATH, OpenAlex, web searches and the issues of this repository. DataCite did not answer reliably on that day.
* **Public proof collections.** The full text of the [Kiwi collection](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#repository-and-branches) of 27 December 2026 was searched for the names and terms of the problem. The titles and summaries of the Principia, Omega, AFTD, alvinhhh, shalunov and wispiANt collections were searched as well. They contain no answer to this problem.
