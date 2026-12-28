# Sources and checks for random monomial algebras

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3557](https://github.com/1337isnot1337/solved-conjectures/issues/3557)

A Claude session found and wrote the proof for Cinna Davis’s project.

## The questions

The source is [Nagel and Petrović, *The weak Lefschetz property and unimodality of Hilbert functions of random monomial algebras*](https://arxiv.org/abs/2402.17618), version 1 of 27 February 2024, later in [Experimental Mathematics](https://scholars.uky.edu/en/publications/the-weak-lefschetz-property-and-unimodality-of-hilbert-functions-/). Page and statement numbers here refer to the arXiv version.

| Statement in the paper | Status |
| --- | --- |
| [Conjecture 3.9](https://arxiv.org/pdf/2402.17618#page=10), failure of the weak Lefschetz property for $`p=1/D^2`$ | **proved**, Theorem 1 |
| [Hilbert functions are almost surely unimodal](https://arxiv.org/pdf/2402.17618#page=4), conjectured in the text after Table 1 | **false** for $`n=3`$, Theorem 3, and for constant $`p`$ in every $`n\ge3`$, Section 3.5. Open for $`n\ge4`$ and $`p\to0`$ |
| [Question 5.4(i)](https://arxiv.org/pdf/2402.17618#page=17), limit 1 for random level algebras | **no**, Theorem 4 |
| [Question 5.4(ii)](https://arxiv.org/pdf/2402.17618#page=18), thresholds | **answered**, Corollary 5 |
| [Question 3.8](https://arxiv.org/pdf/2402.17618#page=8), unimodality of the expected Hilbert function | not treated |

The paper uses the exponent $`D`$ in Conjecture 3.9 and $`D+1`$ in Corollary 3.5 for the added powers. Theorem 1 covers both.

[Corollary 5.6(ii)](https://arxiv.org/pdf/2402.17618#page=18) of the arXiv version says that $`p\le(n-1)!\,D^{-(n-1)}`$ gives limit 1. At this bound the expected number of chosen monomials is about 1, so two or more of them occur with positive probability. Theorem 4, part 2, shows that the limit is not 1 there. For $`p\ll D^{-(n-1)}`$ the statement holds in characteristic zero.

The paper works over an infinite field and does not fix the characteristic in the question. Part 2 of Corollary 5 covers positive characteristic, where the paper’s Corollary 5.6(ii) also needs characteristic zero.

Part 3 of our Corollary 5 is about thresholds in the literal sense $`p\gg g`$. It says nothing against Corollary 5.6(i) of the paper, where $`1-p`$ is at most $`(n-1)!\,D^{-(n-1)}`$.

## Inputs

* Monomial complete intersections have the weak Lefschetz property in characteristic zero, by [Stanley](https://doi.org/10.1137/0601021) and [Watanabe](https://doi.org/10.2969/aspm/01110303). This is used only for the statements with limit 1 and the converse in Corollary 2.
* [Harris’s inequality](https://doi.org/10.1017/S0305004100034241) for increasing events, in Section 4.1.
* The inequalities of Markov and Chebyshev and the Poisson limit of binomial variables.

## Mathematical readings

Two sessions that took no part in the work, one of Claude and one of OpenAI Codex, read the whole proof on 27 December 2026 and found no gap. The Codex session noted that the question on thresholds does not fix the characteristic, and suggested an argument for positive characteristic. Part 2 of Corollary 5 is a shorter form of that argument. It was added after the full readings. The Claude session then read it independently and found no gap, and the Codex session checked that it follows the suggested argument. The last change to the proof was one sentence after Corollary 5, which now names characteristic zero.

## Computer check

This is a check on samples, not part of the proof. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-monomial-lefschetz/check.py) uses the Python standard library. It tests the following.

* Lemma 6 on random ideals in three and four variables, by computing ranks modulo 1,000,003 for a random linear form.
* The injection in Section 3.1, the shape of a loss and inequality (1).
* The counts of $`Q`$ and $`\Gamma`$ in Lemma 7, with $`T_\kappa=\tau(\kappa+1)`$ and $`\tau\in\{2,3\}`$ in place of $`64(\kappa+4)`$, so that wide monomials occur in small degrees.
* The example in Section 3.5 and the configurations in Section 4.2.

It then samples both models. In the table, “excluded” means that the test in Lemma 6 rules out the weak Lefschetz property. Run of 30 seconds with seed 1, for $`n=3`$ and $`p=1/D^2`$:

| $`D`$ | Samples | Property excluded | Not unimodal |
| --- | --- | --- | --- |
| 50 | 5,198 | 51.5% | 8.8% |
| 100 | 2,323 | 87.3% | 25.2% |
| 200 | 499 | 98.0% | 51.7% |
| 400 | 76 | 98.7% | 71.1% |

A separate program with NumPy gave 91% non-unimodal Hilbert functions in 186 samples for $`D=1600`$ and 94% in 65 samples for $`D=3200`$. [Table 5](https://arxiv.org/pdf/2402.17618#page=13) of the paper has 11, 31, 46 and 40 non-unimodal cases out of 100 for $`D=50,100,150,200`$.

For level algebras with $`n=3`$ and $`p=1/2`$, the two events in Section 4.1 occurred together in 4.9% of 39,267 samples for $`D=24`$ and in 6.7% of 3,442 samples for $`D=192`$. The proof gives a limit of at least $`e^{-3}\approx5.0\%`$ along these $`D`$.

The program rejects a time limit that is not finite and positive, fails if a part completes no case, and does not rely on `assert`. `--control` shifts a computed rank and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py 30 1
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Principia, Omega, Mathlib and wispiANt, the arXiv listing for random monomial ideals and general web search. The terms were random monomial ideal, random monomial algebra, random level algebra, weak Lefschetz, threshold, the authors’ names and the arXiv number.

* [Holleben, Theorem 7.4](https://arxiv.org/pdf/2501.12108#page=23), discusses the paper and proves that the weak Lefschetz property fails with probability tending to 1 for algebras built from random simplicial complexes of Linial–Meshulam type. There the number of variables grows and the ideals are squarefree up to added powers. This is a different model, and Conjecture 3.9 is not treated.
* [Mohammadi, Petrović and Sáenz-de-Cabezón](https://arxiv.org/abs/2605.03464) study lcm-lattices of random monomial ideals and do not mention Lefschetz properties.

Semantic Scholar and OpenAlex were over their request limits. The search can miss new or unindexed work.
