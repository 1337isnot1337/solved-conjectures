# The Costello–Elvin interval limit question

[Theorem and proof](PROOF.md) · [Transfer lemma](TRANSFER.md) · [Orbit calculation](ORBITS.md) · [Progression densities](PROGRESSIONS.md) · [Sources and audit](AUDIT.md) · [Exact checks](check_templates.py) · [Issue 1850](https://github.com/1337isnot1337/solved-conjectures/issues/1850)

**The minimum monochromatic proportion converges.** Fix a homogeneous linear equation $`E`$ with integer coefficients. For each $`n`$, minimize over all red-blue colorings of $`[n]`$ the fraction of ordered solutions in $`[n]`$ whose coordinates have the same color. Count repeated coordinates and use zero for empty solution sets. The resulting number $`\mu_E([n])`$ has a limit as $`n\to\infty`$. This answers the [question of Costello and Elvin on p. 285](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2023/0014/0003/JOC-2023-0014-0003-a001.pdf#page=5).

There is a common formula for all the limits. Divide the interval into finitely many equal pieces. In each piece color by residue modulo a fixed integer. For any such table one computes the limiting fraction from finitely many rational polytope volumes. Take the infimum over all tables. [Formula (1)](PROOF.md#1-template-limits) gives the exact expression.

## A stronger conclusion

One may fix any number of colors and any finite list of homogeneous linear systems. On each interval, record the joint vector of frequencies of all color patterns on their solutions. The **sets** of attainable vectors converge in Hausdorff distance to the closure of the vectors from these finite tables. This applies even to a system forcing some coordinates to be multiples of others. One table works simultaneously for the whole list to any prescribed accuracy in the limiting set.

The proof uses the Gowers inverse theorem and the quantitative Leibman theorem. It separates slow variation from periodic data and replaces the remaining polynomial orbit by rational orbits whose full periods have the same limiting statistics. A vector of colors indexed by small-prime factors handles proportional coordinates before this transfer.

See the [earlier three-term bounds and other fixed-length comparisons](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/costello-elvin-interval-limit/PROGRESSIONS.md#comparisons-at-particular-lengths). For [Erdős 1186](https://www.erdosproblems.com/1186) this gives a limiting density for every fixed length. A [separate application of the paired scales](PROGRESSIONS.md) bounds these densities from above as the length grows. We do not determine their order as a function of the length or classify the equations for which the random coloring is optimal.

## Verification

[Lean proves the Costello–Elvin question](../../lean/Conjectures/CostelloMain.lean) for one equation and two colors. The [formal proof](../../docs/verification/shared-lean-20261218.md#costellomain) uses finite Fourier analysis. The formula for the limit, the joint result on systems and the bounds for long progressions remain written arguments.

Written proof by OpenAI Codex for Cinna Davis's collection, 12 December 2026. Author audit only. The Lean proof passed local compilation, an axiom audit and kernel replay. No independent review. Run `python3 -I -B -O check_templates.py` in this directory for exact checks of the finite calculations.
