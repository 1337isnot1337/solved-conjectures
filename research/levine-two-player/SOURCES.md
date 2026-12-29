# Source and scope audit, 12 December 2026

**Source update, 29 December 2026.** [Yanis Boudali, Theorem 1.1](https://doi.org/10.5281/zenodo.25138845) gives a further argument for the upper bound. [Tokengrinder’s Lean theorem](https://github.com/tokengr1nder/LevineHatGame/blob/7a205a532cf9a87c9a0a246ca40f207ed6e4af27/Hat720/Result.lean#L40-L46) gives the bound for almost everywhere measurable rules, measurable rules attaining it and equality of the finite supremum and the infinite value $`7/20`$. We matched the challenge and solution files to the [19 December Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000278-v1.json) without rebuilding. The earlier Guo–Pei–Zhang claim is discussed below.

## Exact question

[Buhler et al., version 8,
Conjecture 2](https://arxiv.org/pdf/1407.4711#page=9) asks whether
$`V_2=7/20`$. The game uses two independent stacks, fair hats and
simultaneous play. The selectors may differ. Conditioning on strategy
randomness reduces upper bounds to deterministic play. The recursive
lower bound is due to earlier work. The [99a tracker](https://teorth.github.io/optimizationproblems/constants/99a.html)
records the unrestricted optimization problem.

The limiting many-player question in
[issue 1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452)
and the graph sampling question in
[PR 1525](https://github.com/1337isnot1337/solved-conjectures/pull/1525)
have different quantifiers. The current argument is about the two-player
problem alone. Its structural reductions do not establish the unrestricted
upper bound.

## Prior-resolution report

After the initial search, [a comment on issue 1764](https://github.com/1337isnot1337/solved-conjectures/issues/1764#issuecomment-7651163290)
identified William Guo, Jonathan Pei and Vincent Zhang's
[The value of Levine's two-player hat problem](https://github.com/willdguo/levine_hat_problem/blob/eb9023b3602ad7480cd96c46c70528dc498ebdda/paper/Levine-Hat-Game.tex#L54-L95).
Their theorem states that arbitrary measurable selectors have optimal
success probability $`7/20`$. Interchanging the two colors gives the same
game. Their [project record](https://github.com/willdguo/levine_hat_problem/blob/eb9023b3602ad7480cd96c46c70528dc498ebdda/README.md)
dates the result to 1 December 2026, before this research.
We checked the statement and scope only. We have neither audited the proof
nor replayed the certificates. These notes preserve the restricted
arguments without claiming priority or a resolution of the conjecture.

## Dependencies and comparison

* [Heilman and Tamuz, Lemma 3.1](https://arxiv.org/abs/2503.09042)
  use the signed Fourier pairing. The small-weight estimate in the proof
  is the usual level-one inequality, included with its exponential-moment
  proof.
* The [analytical framework](https://arxiv.org/abs/2508.01737) and
  [Ruget, Theorem 3](https://hal.science/hal-05886729v1) concern structured
  strategies and composition. The sharpness example here is a recursive
  strategy. The upper bound allows arbitrary behavior on the complement
  of the two cells, including a third cell split among many labels.
* The [December 4 report prepared with ChatGPT](https://hexagonmath.org/pdf/2612.00497v1)
  reports the computer-assisted upper bound $`449/1280`$ in Theorem 1.1.
  I have not certified that computation and do not use it. Section 8.3
  gives a cyclic repair argument with error radius $`3/32`$ on the **three**
  mixed cells and arbitrary continuation. The last step of the proof
  uses its elementary margin argument with the weaker radius $`1/16`$.
  That step and the recursive cyclic construction are credited dependencies.
  A balanced binary split of the third cell can have error $`1/8`$ for
  the prescribed orientation even when the first two cells are exact.
  Our calculation first controls this possibility by comparing the two
  conditionings of the smaller game, then handles small perturbations
  by the weighted sign sum. No recognition theorem for arbitrary optimal
  play is asserted. A recursive splice can inherit a strict improvement
  from a smaller game, as explained in that report's Appendix E.

## Initial search record and checks

For [issue 1764](https://github.com/1337isnot1337/solved-conjectures/issues/1764)
I searched for the two-player Levine game, the notorious hat puzzle,
Conjecture 2, the constant $`7/20`$, equivalent success optimizations and
subsequent bounds. I compared both repository branches, issue and PR
matches, the sources above, the 99a tracker, arXiv, Crossref, DataCite,
aiXiv, project venue and formal-library listings and the Omega and
personal repository searches. I used cached listings where available.
Some follow-up service queries timed out or were rate limited, including
OpenAlex. This bounded screen did not locate a full resolution or the
two-cell stability statement. It does not establish priority.

[The verifier](check_cells.py) checks all 256 rules with four observed
bits and four available labels subject to the two exact cells, together
with 144 reproducible samples on larger alphabets. The direct calculation
includes an extra unobserved position of zero correlation. All arithmetic
is integral or rational. This is an author cross-check of the formulas.
The [written proof](README.md) carries the general result.
