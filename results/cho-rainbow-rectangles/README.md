# Rainbow rectangles in proper edge-colorings

Every proper edge-coloring of $`K_{m,2m}`$ contains a rainbow $`K_{2,m}`$ exactly when $m=1,2,3$. For every $`m\ge4`$ there is an avoiding coloring using the minimum $2m$ colors.

This resolves the question at the start of [Section 3 of Cho, Cummings, Defant and Sonneborn](https://arxiv.org/pdf/1412.3066v3#page=6). The positive cases were known. The construction treats all the remaining widths, including those missed by earlier square constructions.

## Why both orientations matter

Think of a color as an entry of an $m$ by $2m$ array. A rainbow copy uses either two rows and $m$ columns or two columns and all $m$ rows. The first requirement leads to a matching problem on the symbols. The second asks for two disjoint column palettes. The construction obstructs every such matching while keeping every pair of columns intersecting. We give a separate array for five rows.

## Evidence

* The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/PROOF.md) gives the formulas, the five-row array and the checks for both orientations.
* The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/AUDIT.md) compares earlier examples, records two independent mathematical readings and explains the limits of the search for prior resolutions.
* The [Python verifier](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/check.py) checks widths 4 through 64 and directly enumerates the two-row candidates through width 8. Run `python3 -I -B check.py` in this directory. The proof uses no computational assumption.



[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3377) with Claude Sonnet 5.6.

[Valentin Strach’s 27 December release](https://zenodo.org/records/25693939) credits the original authors for the small cases, [this project](https://github.com/1337isnot1337/solved-conjectures/pull/3096) for the full range and Claude Opus 5.6 for the Lean code. It includes the [classification and a four-row, nine-column example](https://github.com/ValentinStrach/rainbow-rectangles/blob/2f65fea66ea27488346957d8243c63fd69eb30b7/RainbowRectangles/Main.lean#L545-L567).

**Lean status:** full. The written theorem is [proved in Lean](FORMALIZATION.md). It concerns proper colorings of a particular family of bipartite hosts. The [balanced complete-graph problem](https://www.erdosproblems.com/811) is separate.
