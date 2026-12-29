# The question and related work

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3604)

## The question

J. Li and Q. Liao, [Typical dynamical properties of operators on ℓ_p](https://arxiv.org/pdf/2609.10957v2#page=30), Question 5.9, version 2 of 17 September 2026. For $`X=\ell^p(\mathbb Z)`$ with $`1\lt p<\infty`$, is the set of mixing operators dense in $`\{I+B_w:w\in c_0(\mathbb Z)\}`$ with the operator norm?

## Related work

* The same paper proves that a typical operator $`I+B_w`$ is weakly mixing, and that the topologically ergodic ones and the mildly mixing ones are meager (Theorem 5.2, Proposition 5.3 and Corollary 5.4). Mixing operators belong to both classes.
* Lemma 5.7 of the paper identifies the identity plus a shift with a translation on polynomials. The proof here uses the same model.
* For unilateral shifts, S. Grivaux proved that the identity plus a weighted shift is always mixing (Hypercyclic operators, mixing operators, and the bounded steps problem, J. Operator Theory 54, 2005), as quoted in the introduction of [arXiv 2610.15023](https://arxiv.org/abs/2610.15023). This does not settle the bilateral question. If one weight of a bilateral shift is zero, the operator splits, and it is not hypercyclic on the left part.
* S. Shkarin, [Existence theorems in linear chaos](https://arxiv.org/abs/0810.1192v2), proves in Theorem 6.9 and Remark 6.10 that for a dense $`G_\delta`$ set of weights in $`c_0(\mathbb Z)`$ the operator $`I+B_w`$ is hypercyclic on $`\ell^p(\mathbb Z)`$, $`1\le p<\infty`$. The density of the stronger property of mixing is the subject of Li and Liao’s question. He’s earlier answer is described below.
* The same paper shows in Corollary 13.23 that $`I+B_w`$ is never hypercyclic on $`\ell^2(\mathbb Z)`$ if the weights at $`n`$ and $`-n`$ have the same modulus for all $`n`$. So some asymmetry of the weights is needed.

## Earlier announcement

DataCite registered [Zixuan He’s announcement](https://api.datacite.org/dois/10.5281/zenodo.24767525) at 02:40 UTC on 3 December 2026. The abstract names Question 5.9, allows zero entries in the target sequence and gives an operator-norm approximation by a single shift perturbation that mixes for all sufficiently late iterates of each pair of open sets. This is exactly the question on $`\ell^p(\mathbb Z)`$ for $`1\lt p\lt\infty`$.

[Zenodo removed the deposit](https://zenodo.org/records/24767526) on 18 December 2026. The full paper survives in [World Research State](https://worldresearchstate.com/research/papers/WRS-P001793/v/1/) and in [the author’s archive](https://github.com/eli3360593302-hue/published-preprints/blob/3525e0740fbea6f1e075f7604c2d7fd9708b9175/papers/abc-p-2104/v1.0/Norm%20density%20of%20topological%20mixing%20for%20compact%20bilateral%20weighted-shift%20perturbations%20of%20the%20identity.pdf). GitHub recorded a public push containing this PDF on 3 December at 02:42:15 UTC (event 29025554038). Theorem 1 on page 2 fixes $`p`$ before choosing the weights. For interpolation, [He, Section 2.1](https://worldresearchstate.com/research/papers/WRS-P001793/v/1/paper.pdf#page=2) uses Li and Liao’s Lemma 5.1, which cites [Rodríguez-Martínez, Lemma 2.2](https://doi.org/10.1007/s00020-011-1936-6). Lemma 2 on page 3 uses a diagonal map to carry mixing estimates across a finite block of new weights. The proof extends the truncation to the left in blocks and controls the effect of the remaining tail.

Our [written proof](PROOF.md) models iteration by translating polynomials and chooses weights to the left one at a time. It also covers $`\ell^1(\mathbb Z)`$ and $`c_0(\mathbb Z)`$. In [Farzan Ahmed Hossain’s formalization](FORMALIZATION.md), `exists_weight_isMixing_lp_c0` chooses a single weight sequence for all the spaces at once. These are differences in the statements. We make no claim of priority for them.

## Search for an earlier resolution

On 27 December 2026 (UTC) I searched arXiv papers on hypercyclicity since 11 September 2026, DataCite with Zenodo, Semantic Scholar, GitHub code and issues, the web, and several public collections of AI-assisted results, among them https://github.com/wispiANt/lean-proofs, the Omega Institute tracker, Open Math Agents, Principia Math and the Kiwi collection. Semantic Scholar listed no paper that cites the source. An [open-problem catalogue](https://github.com/10m-u/open-problems-catalog) marked the question as open on 8 October 2026. That search missed He’s announcement. OpenAlex was not available. Unindexed, unpublished or very recent work could have been missed.
