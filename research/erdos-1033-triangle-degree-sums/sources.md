# Source and scope, 11 December 2026

The target in [issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361) is the estimate for $`h(n)`$ in [Erdős, 1993, Chapter V, problem 3, pp. 343–344](https://doi.org/10.1080/16073606.1993.9631741), as transcribed in [Erdős Problems 1033](https://www.erdosproblems.com/1033). Among simple graphs with $`n`$ vertices and strictly more than $`n^2/4`$ edges, minimize the largest sum of ambient degrees on a triangle. A matching lower and upper leading coefficient would determine the asymptotic value just above Mantel's threshold.

## Prior work

* The specific proposed lower coefficient $`2(\sqrt3-1)`$ is false. The [forum](https://www.erdosproblems.com/forum/thread/1033) credits rickyc and ChatGPT for the butterfly construction. [Wouter CvB, 27 July 2026, Lemmas 1–2](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf) optimizes its parameters. The polynomial, example and resulting upper bound are prior work.
* An August comment in the same thread reports optimality within the butterfly support, including measurable variations of two blocks. We do not claim priority for that special case. Here the independent side may be arbitrary and even the support of the complement is free. The cut inequality does not prescribe any support for cross edges.
* [The formal-conjectures file at 1c48967](https://github.com/google-deepmind/formal-conjectures/blob/1c48967dc0ab61d4e768c79002af15711c18016f/FormalConjectures/ErdosProblems/1033.lean) distinguishes the disproof from the sharp estimate. It also records Fan's lower bound and a verified $`7/5`$ bound. A [recent flag algebra manuscript](https://airr.science/papers/ARR-2026-4T0M5SNG8C9DWSBK/) reports a general lower bound of $`117/80`$ for sufficiently large orders. This note does not rely on those lower bounds.

I checked the forum, the cited optimization, the formal-conjectures record, [the research index](https://erdosproblems.ai/problems/1033), both repository branches and the open and closed issue and pull request inventories. Searches included the old number 904 via the problem history, 1033, triangle degree sums, Bollobás and Erdős, Laskar, butterfly optimality, independent sets, flag algebra bounds and the optimized decimal. I did not locate a sharp general lower bound or this cut inequality. This is a bounded search. The main remaining obstacle is common-neighbor coverage, as described in the [overview](README.md).

## Checks

Run `python3 check.py` here with SymPy 1.14. It checks polynomial identities, discriminants, signs and feasibility of the equality parameters over the rationals. The charging argument and the equality deductions are written proofs. The check does not formalize them.
