# Review record

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

Claude wrote both proofs. The readers below are OpenAI Codex sessions that did not develop them. These are internal readings by AI systems. The proofs have not been refereed. They were [formalized in Lean](FORMALIZATION.md) after these readings.

| Reader | File and SHA-256 | Outcome |
| --- | --- | --- |
| First Codex session | [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/c3df051e9b6b79fb032cd5f7b38ff175b0771353/research/separable-packing-constant/PROOF.md), `76b01f0dfde70053e74842d29ea588bf15572f735a836a64517ffab6987c2c46` | Pass, all six sections, with small wording corrections |
| Second Codex session | the same file | Pass, all six sections, with the same corrections and a separate search for earlier work |
| Both sessions | [corrected PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/a6c67114195d74e61c7c67b3033ac42a222ff783/research/separable-packing-constant/PROOF.md), `551f6610aaf1694b829047d0ef6e9411ac3ddc0d109bdb8a8b9b4eb9a4917a5e` | Pass, each compared the changes with the version above |
| Both sessions | [LATTICE.md](https://github.com/1337isnot1337/solved-conjectures/blob/a6c67114195d74e61c7c67b3033ac42a222ff783/research/separable-packing-constant/LATTICE.md), `53bffae385e71c68edf56def79703dde56a6309a3ba361cccbeb9192fedcc524` | Pass, all four sections, with small wording corrections |

The readers worked from the text and ran no computation. They took the named theorems of Enflo, Nash-Williams, Bessaga–Pełczyński and James as given. Each file has had two full readings.

The points they checked include

- the quotient-distance comparison in Lemma 3.1 and its constants,
- the transfinite recursion when the density of the space is a singular cardinal,
- the front argument for Lemma 4.3 and the limit step of Lemma 4.4,
- the step from trees of every countable rank to a copy of $`c_0`$,
- the probability estimate and the single exceptional index in Section 5,
- the normalisation of the sequence in Lemma 3 of LATTICE.md, and the count of short group elements in its Section 4.

## Changes after the readings

- In PROOF.md the corrections exclude the zero space from the bound $`1\le\gamma(X)`$, rename a fixed subspace from $`Y_0`$ to $`Y_*`$, spell out the choice of a 1-separated sequence, set $`I_0=\varnothing`$, allow a finite list of points when $`K`$ is finite, and credit an earlier theorem that covers $`K=[0,1]`$. Both readers then checked them.
- In LATTICE.md one sum in Section 4 now shows its range $`1\le a\lt b`$, one sentence covers the case $`G=\varnothing`$, and the last lines of Sections 2 to 4 say that the group is $`R'`$-dense for every $`R'\gt R`$. The readers proposed these.
- Afterwards only bylines, link addresses and the TeX commands for large brackets changed.
