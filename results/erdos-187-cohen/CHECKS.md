# Checks for Cohen's logarithmic question

**Scope.** The [proof](PROOF.md) constructs one two-coloring with $`L(d)=O(\log d/\log\log d)`$. This excludes every fixed positive multiple of $`\log d`$ as an infinitely-often guarantee. It does not determine the optimal rate. The earlier [set characterization](https://doi.org/10.5281/zenodo.24974745) treats a different question.

**Status on December 11, 2026.** These are checks by the author of the written argument. There has been no independent mathematical review or external acceptance. The main theorem has since been [proved in Lean](FORMALIZATION.md). The [owner's December 11 instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure during the stated week.

## Source and duplicate audit

The [landing page](README.md) records the historical statements and prior work. I checked the infinite-difference formulation in Erdős's 1977 paper, the Beck bound in the 1979 account, and the remaining question on p. 7 of Henriksson's December 8 preprint. I compared the construction with Sections 2–6 of the September OpenAI paper, which supply the single-scale ingredients. The grid argument, control of repeated keys across levels and selection of one outer coloring for all levels are the additions claimed here.

The repeated search through `2f6d08539` on main and `a184abe7f` on research included the exact problem and award numbers, Cohen with common difference, logarithmic length, prescribed progressions and the superexponential bounds. I checked the earlier screening notes and repeated the public problem, discussion, preprint, deposit, catalogue, code and issue searches. The problem page, claims, thread, aiXiv, Grand Challenge and Erdős Problem a Day text snapshots matched the earlier ones. The repeated award and repository searches included Henriksson's submission and the older formalization work. I found no earlier answer to the specific rate question. Citation indexing and site searches have the limitations described on the landing page.

The files used for the comparison had the following SHA-256 digests.

| Source | Digest |
| --- | --- |
| [September cyclic construction](https://raw.githubusercontent.com/openai/math/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf) | `042acea33a57b58d17600a9ec5e0d8d6f424787c5edf28b9d8d5f9bd9297bd18` |
| [December set characterization](https://zenodo.org/records/24974745/files/Erdos-187-monochromatic-progressions.pdf) | `273dc3584af49634fe1c4c51865e3e161a2612988d51020747a25d5e646f130d` |

## Mathematical audit

- **Uniformity in the last level.** Each band requires only a length-$`k`$ subprogression. All levels past $`i+2`$ use nested grids, so there is at most one cut to make to freeze the entire tail. A constant tail is immaterial for equality patterns. For counts through one specified tuple it is already fixed.
- **Rounding.** In a box the unrounded lifts can protrude across a cut. They are kept on the same real interval enlarged by the one-sided rounding error. For a close pair, proportionality in every coordinate and division by $`\Delta_D`$ show that the progression in the box is rounded by a single monotone floor. For separated visits the norm comparison uses $`Dq/R=o(1)`$. The target-level separation uses the lower edge $`d\ge A_i`$ as well as the upper edge $`kd<P_i/2`$.
- **Short returns.** A small label return forces small displacement modulo one because the return gap divides $`M`$. After choosing the lift, a coordinate crossing the cut is explicitly encoded on its own grid, including equality at the cut. All others contribute only six unknown coefficients to the squared norm. There is no cost of $`D\log q`$ in the count of band words.
- **Conditioning.** The short-gap union bound conditions on the bits at the other levels, never on the good event about positive keys. The exponent $`31/32`$ is strictly larger than both $`15/16`$ and $`9/10`$. The cost of allowing $`k^{9/10}`$ arbitrary point changes remains below both random-choice exponents.
- **Long returns.** Counting positive keys without controlling how they recur would be insufficient. Sorting a block by box preserves visit order inside the box. The box lemma then bounds runs. At levels larger than $`h/\eta`$ the extra scalar label forces slow last-coordinate motion. It is enough to bound the changes of the sum on one of the blocks, since the lower-level count applies on every block.
- **Local lemma.** The absolute positions of fine uniform bins are eliminated only in words with an actual repeated tuple, using a fixed anchor to restore translation. A word without repeats pays the full $`O(\eta k)+o(k)`$ cost. The order of parameter choices makes this cost small first, then makes the block perturbation counts small. The sums through one variable converge uniformly over finite cutoffs. Compactness is used after constructing a coloring avoiding all earlier bands simultaneously.

## Exact finite checks

Run `python3 -I -O -B verify.py` in this directory with Python 3.12 or newer. The [checker](verify.py) uses signed integer arithmetic with all coordinates scaled by the common period. The finite parameters are chosen to exercise the local geometric inequalities, including near returns where merely counting distinct keys could miss long repetitions.

The test uses 40 terms, two coordinates, $`B=16`$, $`R=2^{24}`$, $`q=8192`$, $`U=256`$ and $`M=60`$. It directly constructs the rounded points from the integer input. It checks affinity on box visits, the monotone-floor formula for close pairs, separated multiplicities, change bounds per key on slow progressions and reconstruction at the cuts. It includes negative starting points, rational fractions of periods, rounding ties and both directions of cut crossing.

The run passed for 4,400 progressions. There were 4,883 close and 6,847 separated boxes with at least two visits, 2,360 slow words, 800 words in the separation range, 490 short-return words and 60 coordinate crossings in the latter group. Categories overlap. This checker does not construct the asymptotic random coloring or certify the counting arguments.
