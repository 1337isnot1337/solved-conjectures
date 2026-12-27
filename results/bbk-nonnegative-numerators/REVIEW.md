# Review record for Conjecture 5.4 of Banerjee, Bringmann and Keith

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

[Conjecture 5.4 in arXiv:2601.04014v1, page 16](https://arxiv.org/pdf/2601.04014v1#page=16) reads $`G_{k,n}(q)=\sum_{j=0}^n\frac{z_{k,j}(q)}{1-q^{2j+1}}`$, “where all $`z_{k,j}(q)`$ have nonnegative coefficients”. The paper does not say whether the $`z_{k,j}`$ are polynomials and leaves out that they depend on $`n`$. The theorem here gives polynomials with nonnegative integer coefficients for every pair $`(k,n)`$, so it covers the weaker readings too. A choice that depends only on $`k`$ and $`j`$ is impossible, because $`G_{1,1}-G_{1,0}`$ has negative coefficients.

## Mathematical readings

Two sessions that took no part in the work each read a part.

* **Sections 1 to 5.** A Codex session read the proof against the source and found no gap. It asked for the remark that the numerators depend on $`n`$, which was added. It read the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/9014943054b4feb891f33ccd3db2cbaea6ca2eb3/research/banerjee-bringmann-keith/numerators.md) with SHA-256 `2f2b971650dfcde21d7fbf8e4e5d289ef969c594f4167ddf98b05d8991bf668c`.
* **Sections 4 and 6 and the programs.** Another Codex session read `steps.cpp` (`a7c59c4c69d44a81e6b7838f321311923ff2f5cf700dcd6a7be12133bf6e553a`), `tails.py` (`9532e793e1c3cac56613c1e62420a344dd2ce71fed4780620349d66c07c2e125`) and `pairs.json` (`8d401a335bcac0acbfc1a4ff22c4ec6266e0a7d55edb09e4dad4dcf11d7807b4`) and passed them, on condition that the full runs succeed.

The published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/PROOF.md) differs from the version read in the byline, the remark on $`n`$, the links and GitHub’s delimiters for formulas. In `tails.py` only a file name in the opening comment changed.

The proof uses Sections 1, 2 and 8 and Lemma 8.1 of the [proof of Conjecture 5.2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/PROOF.md), which has its own [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/REVIEW.md).

These are internal readings of the mathematics. They do not judge priority.

## Computations the proof depends on

| Program | Range | Result |
| --- | --- | --- |
| `steps.cpp` | $`9\le a\le80`$, $`a\lt b\lt a^2+3a`$ | `ALL OK` in all 72 rows, 24,356,859,156 coefficients, in the [hosted run](https://github.com/1337isnot1337/solved-conjectures/actions/runs/52099239145/job/161096011682) |
| `tails.py` | $`3\le a\le80`$, all $`b`$ below the bound of Section 2 | `ALL OK`, 180,258 pairs, 48 of them by `pairs.json`, in the same run |

Two short programs written separately agree with these. One expands both sides for the 48 listed pairs as power series, past the point where they are periodic. The other computes the coefficients for $`9\le a\le17`$ and every $`b`$ in Python integers. The smallest quotient of $`y(N-t)`$ and $`c/r`$ there is 1.025, at $`a=9`$.

## Search for earlier answers

The search ran on 27 December 2026 UTC and found no earlier proof or disproof of Conjecture 5.4.

* **The source.** arXiv has only version 1.
* **Citing papers.** Semantic Scholar lists seven papers that cite the source: arXiv [2601.19845](https://arxiv.org/abs/2601.19845), [2410.14190](https://arxiv.org/abs/2410.14190), [2604.05403](https://arxiv.org/abs/2604.05403), [2606.30208](https://arxiv.org/abs/2606.30208), [2609.05961](https://arxiv.org/abs/2609.05961), [2612.08279](https://arxiv.org/abs/2612.08279) and [2612.10649](https://arxiv.org/abs/2612.10649). Their full texts were searched for the conjecture and for partial fractions. None treats it.
* **Web and collections.** Two web searches and seven public collections of proofs gave nothing on it. The entries of the Omega Institute on Andrews and El Bachraoui concern [other conjectures](https://arxiv.org/abs/2507.09276) on related series.
* **GitHub.** A code search for the arXiv number found copies of the source and of papers that cite it, and one [proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md) about another question of Andrews and El Bachraoui, with negative coefficients. None treats Conjecture 5.4.
