# The question and related work

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3604)

## The question

J. Li and Q. Liao, [Typical dynamical properties of operators on ℓ_p](https://arxiv.org/pdf/2609.10957v2#page=30), Question 5.9, version 2 of 17 September 2026. For $`X=\ell^p(\mathbb Z)`$ with $`1\lt p<\infty`$, is the set of mixing operators dense in $`\{I+B_w:w\in c_0(\mathbb Z)\}`$ with the operator norm?

## Related work

* The same paper proves that a typical operator $`I+B_w`$ is weakly mixing, and that the topologically ergodic ones and the mildly mixing ones are meager (Theorem 5.2, Proposition 5.3 and Corollary 5.4). Mixing operators belong to both classes.
* Lemma 5.7 of the paper identifies the identity plus a shift with a translation on polynomials. The proof here uses the same model.
* For unilateral shifts, S. Grivaux proved that the identity plus a weighted shift is always mixing (Hypercyclic operators, mixing operators, and the bounded steps problem, J. Operator Theory 54, 2005), as quoted in the introduction of [arXiv 2610.15023](https://arxiv.org/abs/2610.15023). This does not settle the bilateral question. If one weight of a bilateral shift is zero, the operator splits, and it is not hypercyclic on the left part.
* S. Shkarin, [Existence theorems in linear chaos](https://arxiv.org/abs/0810.1192v2), proves in Theorem 6.9 and Remark 6.10 that for a dense $`G_\delta`$ set of weights in $`c_0(\mathbb Z)`$ the operator $`I+B_w`$ is hypercyclic on $`\ell^p(\mathbb Z)`$, $`1\le p<\infty`$. New here is that the stronger property of mixing is dense.
* The same paper shows in Corollary 13.23 that $`I+B_w`$ is never hypercyclic on $`\ell^2(\mathbb Z)`$ if the weights at $`n`$ and $`-n`$ have the same modulus for all $`n`$. So some asymmetry of the weights is needed.

## Earlier announcement

DataCite registered [Zixuan He’s announcement](https://api.datacite.org/dois/10.5281/zenodo.24767525) at 02:40 UTC on 3 December 2026. The abstract names Question 5.9, allows zero entries in the target sequence and gives an operator-norm approximation by a single shift perturbation that mixes for all sufficiently late iterates of each pair of open sets. This is exactly the question on $`\ell^p(\mathbb Z)`$ for $`1\lt p\lt\infty`$.

The abstract describes leftward extensions of a truncation in finite blocks, a diagonal intertwining operator and a tail estimate that preserves earlier witnesses. [Zenodo removed the deposit](https://zenodo.org/records/24767526) on 18 December 2026. We could compare the statement and outline only.

Our [written proof](PROOF.md) models iteration by translating polynomials and chooses weights to the left one at a time. It also covers $`\ell^1(\mathbb Z)`$ and $`c_0(\mathbb Z)`$, which are outside the range stated in the abstract. [Farzan Ahmed Hossain’s formalization](FORMALIZATION.md) includes both extensions. We make no claim of priority.

## Search for an earlier resolution

On 27 December 2026 (UTC) I searched arXiv papers on hypercyclicity since 11 September 2026, DataCite with Zenodo, Semantic Scholar, GitHub code and issues, the web, and several public collections of AI-assisted results, among them https://github.com/wispiANt/lean-proofs, the Omega Institute tracker, Open Math Agents, Principia Math and the Kiwi collection. Semantic Scholar listed no paper that cites the source. An [open-problem catalogue](https://github.com/10m-u/open-problems-catalog) marked the question as open on 8 October 2026. That search missed He’s announcement. OpenAlex was not available. Unindexed, unpublished or very recent work could have been missed.
