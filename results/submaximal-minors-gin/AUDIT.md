# Sources and checks for submaximal minors

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3632](https://github.com/1337isnot1337/solved-conjectures/issues/3632)

A Claude session found and wrote the proof for Cinna Davis’s project.

## The question

The source is [Yu, *On the weak and strong Lefschetz properties for initial ideals of determinantal ideals with respect to diagonal monomial orders*](https://arxiv.org/abs/2506.05193), version 2 of 2 July 2026. [Question 2](https://arxiv.org/pdf/2506.05193#page=28) asks whether $`\mathrm{gin}(\mathrm{in}(I_t))=\mathrm{gin}(I_t)`$ for all $`t=m-1=n-1`$. The field has characteristic zero, and the generic initial ideals are taken for the reverse lexicographic order. Theorem 1 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/submaximal-minors-gin/PROOF.md) says yes and gives the ideal. Yu notes that a positive answer makes the bound in Theorem 4.3 of the paper sharp.

## Inputs

* The minors are a Gröbner basis for a diagonal order, and both quotients are Cohen–Macaulay, as cited on [page 2](https://arxiv.org/pdf/2506.05193#page=2) of the paper. The ideal of submaximal minors has height 4.
* Standard facts on reverse lexicographic generic initial ideals, as in [Lemma 2.4](https://arxiv.org/pdf/2506.05193#page=5) of the paper.
* The [lemma of Wiebe and Murai](https://arxiv.org/pdf/2506.05193#page=2) that the property passes from an initial ideal to the ideal. For $`I_t`$ with $`m=n`$ the paper also obtains the strong Lefschetz property from the theorem on simplicial spheres. The proof does not need this.
* The strong Lefschetz property of $`K[y,z]/(y^{q+1},z^{q+1})`$ in characteristic zero.
* Only for Corollary 2: the main theorem of the paper and its computations for the $`3\times4`$, $`3\times5`$ and $`4\times5`$ matrices.

## Mathematical readings

An OpenAI Codex session that took no part in the work read the whole [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/submaximal-minors-gin/PROOF.md), compared the statements with the paper, and found no gap. Two references in the text follow its suggestions. A second independent reading has been requested.

## Computer check

The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/submaximal-minors-gin/check.py) uses the Python standard library and runs for about seven seconds. It computes over the field with $`2^{31}-1`$ elements.

* For $`3\le n\le7`$ it builds the initial ideal from the diagonals of all $`(n-1)`$-minors and applies the specialization of Section 2. It confirms the ideal of Lemma 3 in every degree up to $`2n-3`$, the Hilbert function (3) and the bijections (2).
* For $`t=2`$ and the sizes $`3\times3`$, $`3\times4`$, $`3\times5`$, and for $`t=3`$ and the sizes $`4\times4`$, $`4\times5`$ it takes random linear forms and computes the ranks of all maps. The results agree with the table in the [overview](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/submaximal-minors-gin/README.md). Full rank over a finite field proves full rank for general forms in characteristic zero. The failure for $`4\times5`$ is only observed for random forms. The proof takes it from the paper.

The program does not rely on `assert`. `--control` uses a wrong power of $`y+z`$ and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Omega, Mathlib, wispiANt and xiaoti-kuangzuo, GitHub code and general web search. The terms were generic initial ideal, determinantal ideal, submaximal minors, Lefschetz, the author’s name and the arXiv number. We found no answer. The search can miss new or unindexed work.
