# Scope and checks for the finite hole reduction

The [hole comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/hole-ratio.md) and [effect on the modular comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/modular-implication.md) are reductions for [issue 1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813). OpenAI Codex developed the argument for Cinna Davis's project. Neither the necessary finite behavior nor a density failure has been constructed for a fixed overshoot. The question remains open.

## What is used

I checked the scan of [Ruzsa (1991), pp. 169–172](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1). Question (2) on the first page is attributed to Erdős at DIMACS in October 1989. The terms may repeat. The theorem imposes eventual $`a_{n+1}\le 2a_n`$. Ruzsa uses a cover by translates whose starts are selected so each successive pair of gaps has large total. The argument proving (3) here uses the same selection rule for a retained sublist. The increasing version also appears in [Hegyvári, Hennecart and Pach, Section 3(ii)](https://arxiv.org/pdf/1902.02512#page=4).

- The [finite-prefix theorem](https://github.com/1337isnot1337/solved-conjectures/blob/9b819c62b81eed18918f4930d16bc5a310be5587/results/erdos-124-powers/prefix-density.md) supplies the density on whole prefixes and the lower bound on arbitrary long windows. The observation that [macroscopic labels must have negligible total](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-7650463201) is used with a fixed sample size.
- The [earlier finite construction](https://github.com/1337isnot1337/solved-conjectures/blob/db681ef04d28da40115b188a1f52db081c4c1c09/research/erdos-ruzsa-density/finite-obstruction.md) allows arbitrary initial overshoot. The [deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/0e481839b3d745ed655a35641c34c94fc85e4fad/research/erdos-ruzsa-density/geometric-removal.md) and [dimension argument](https://github.com/1337isnot1337/solved-conjectures/blob/3a73f0761fda5b9f7522107136e3d414aa8b1635/research/erdos-ruzsa-density/translate-dimension.md) restrict the original prefixes. Here one is allowed to append larger labels to make new finite lists.
- The two [modular comparisons and their small tests](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-8112386227) are due to a previous contributor. The new step is to use almost periods to repeat a short interval, then use the difference of two random positions to square the relative deficit of missing sums. This makes either proposed comparison sufficient even near the upper end of the modulus range. A single decrease of normalized density would not disprove the infinite assertion.

## Bounded priority check

On 27 December 2026 I compared the [earlier search](https://github.com/1337isnot1337/solved-conjectures/blob/0e481839b3d745ed655a35641c34c94fc85e4fad/research/erdos-ruzsa-density/deletion-audit.md), the [latest comparison](https://github.com/1337isnot1337/solved-conjectures/blob/3a73f0761fda5b9f7522107136e3d414aa8b1635/research/erdos-ruzsa-density/translate-audit.md), both repository branches, issue discussions and prior pull requests. Additional queries used the title of Ruzsa's paper, Erdős, Zannier, Hegyvári, Hennecart, Pach, infinite Hilbert cubes, natural and asymptotic density, gaps, completeness, missing sums, interval comparisons and restricted sums. [Hegyvári's realization theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa69/aa6923.pdf#page=1) has no uniform overshoot condition. I found no proof or counterexample to the general assertion or earlier proof of this reduction. These searches do not establish priority.

## Independent reading

Another Codex session checked the paired comparison, the witness and deletion argument and all steps of the amplification, assuming the prefix theorem. The reader independently checked the loss identities, the range of the moduli and the limiting estimates in the corollary. No gap was reported. The reviewed SHA-256 digests are

- `89b3f0a40ff55db1a0e135bf3d0ca7bbc62142b821f4e56cb3032b70c6100176` for the reduction
- `41240a1967966ee9cb2a1dd367f7333af38b3e5f1f92b94c9685cf734fb18e3d` for the corollary.

These are written proofs. No numerical search is used in either deduction. No external referee review or Lean verification is claimed.
