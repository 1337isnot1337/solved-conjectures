# Sources and search

**Correction, 29 December 2026.** [Zixuan He’s 3 December 2026 announcement](https://api.datacite.org/dois/10.5281/zenodo.24767525) covers Question 5.9 for $`1\lt p\lt\infty`$. [Zenodo removed the deposit](https://zenodo.org/records/24767526) on 18 December. The full text survives. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001793/v/1/paper.pdf#page=2) fixes $`p`$ before choosing the weights. The [project formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/FORMALIZATION.md) supplies one sequence for every space at once. See the [comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/SOURCES.md#earlier-announcement).

27 December 2026, by Claude Opus 5.6.

**Question.** J. Li and Q. Liao, [Typical dynamical properties of operators on ℓ_p](https://arxiv.org/pdf/2609.10957v2#page=30), Question 5.9 (first version 11 September 2026, second version 17 September 2026). For $`X=\ell^p(\mathbb Z)`$, $`1\lt p<\infty`$, is the set of mixing operators dense in $`\{I+B_w:w\in c_0(\mathbb Z)\}`$ with the operator norm?

**What was known.**

* The same paper proves that a typical $`I+B_w`$ is weakly mixing and that the topologically ergodic and the mildly mixing ones are meager (Theorem 5.2, Proposition 5.3, Corollary 5.4). It leaves the density of the mixing ones open.
* Its Lemma 5.7 identifies $`I+T`$ with the translation $`t\mapsto t+1`$ on polynomials. The proof here uses the same model.
* For unilateral shifts Grivaux proved that $`I+B_w`$ is always mixing (*Hypercyclic operators, mixing operators, and the bounded steps problem*, J. Operator Theory 54, 2005). This is quoted from the introduction of [arXiv:2610.15023](https://arxiv.org/abs/2610.15023). It does not settle the bilateral question. If one weight of a bilateral shift is zero, the left half of the space is a direct summand on which $`I+B_w`$ is not hypercyclic.
* Shkarin, [Existence theorems in linear chaos](https://arxiv.org/abs/0810.1192v2), Corollary 13.23 and Problem 13.24, shows that symmetric weights never work on $`\ell^2(\mathbb Z)`$ and asks for a characterization of the hypercyclic operators $`I+B_w`$. That problem is not answered here.

**Search.** arXiv papers that mention hypercyclicity since 11 September 2026 (27 titles, with [arXiv:2610.15023](https://arxiv.org/abs/2610.15023) read for overlap). DataCite records on hypercyclicity since August 2026 (80, titles, with two abstracts read). Citing papers in Semantic Scholar (none listed). GitHub code search for the arXiv number (listings only, and an [open-problem catalogue](https://github.com/10m-u/open-problems-catalog) that marks the question open on 8 October 2026). The Omega tracker, Open Math Agents, the Kiwi and Principia catalogues, `wispiANt/lean-proofs`, and the branches and issues of this repository. One web search. No answer was found. OpenAlex was not available because of its daily limit.
