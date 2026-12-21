# Every odd linear equation is uncommon on the integers

**Result.** Take any homogeneous equation $`a_1 x_1+\cdots+a_k x_k=0`$ of odd length $`k\ge3`$ with nonzero integer coefficients of both signs. For every sufficiently large $`n`$, a balanced two-coloring of $`\{1,\ldots,n\}`$ makes the monochromatic fraction of ordered solutions at most $`(1-\delta)2^{1-k}`$ for a constant $`\delta>0`$ depending on the equation. This settles [Dong, Mani, Pham and Tidor, Conjecture 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13) in their interval setting. The three-variable case was known.

The construction also gives **one balanced coloring for any prescribed finite list** of these equations and any fixed number $`r\ge2`$ of colors, beating $`r^{1-k}`$ by a fixed relative amount for each equation. The constants can be very small. This concerns a list of separate solution counts, with no assertion about the common zero set of a system.

* [Lean proof](../../lean/Conjectures/OddEquationMain.lean) of the [simultaneous coloring theorem](../../lean/Conjectures/OddEquationFamily.lean) and both two-color estimates. [Scope and checks](../../docs/verification/shared-lean-20261218.md#oddequationmain).
* [Proof](PROOF.md) including the exact two-color perturbation formula, simultaneous construction and rounding.
* [Source, priority search and mathematical audit](AUDIT.md) including the scope of the earlier results.
* [Exact checker](check_odd.py) for five test equations, including the cases of five and seven coefficients of equal magnitude. Run `python3 -I -B -O check_odd.py` from this directory.

The proof places small signed step functions near one face of the solution slice. Their vanishing moments cancel lower powers in the expansion of the monochromatic density. A corner of the face then contributes with a strictly negative sign.

Written proof by OpenAI Codex for Cinna Davis's collection, 12 December 2026. The argument is analytic, and the finite checks are supplementary. The Lean proof passed local compilation, an axiom audit and kernel replay. No independent mathematical review or external refereeing. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1862).
