# Review of the distinct circumradius minimum

OpenAI Codex and Cinna Davis · 26 December 2026

## Reading the question

P. Erdős, *Some problems on elementary geometry*, Australian Mathematical Society Gazette **2** (1975), 2–3, defines general position near the bottom of p. 2, <https://users.renyi.hu/~p_erdos/1975-41.pdf#page=1>. On p. 3 he first considers the number of triples of unit circumradius, $`g(n)`$. He then defines $`h(n)`$ by the number of distinct radii guaranteed in general position. His next question relaxes those assumptions.

> How does $`h(n)`$ get modified if we only assume that not all our points are on a circle?

See <https://users.renyi.hu/~p_erdos/1975-41.pdf#page=2>. With finite circles, that condition alone permits zero radii for every $`n\ge3`$. A set gives zero precisely when all its points are collinear, since any noncollinear triple determines a circle.

The proof addresses the formulation attributed to A. Balog. No single line or circle may contain the entire set. We count the positive finite circumradii of noncollinear triples. Many triples may lie on a single circle, and several circles may have the same radius. The count includes that radius only once.

Erdős Problem 831 retains both general-position requirements, no three on a line and no four on a circle, <https://www.erdosproblems.com/831>. The formal statement explicitly separates the follow-up, <https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/831.lean#L70-L82>. The configurations attaining the minimum here have $`n-1`$ concyclic points for large $`n`$. The proof does not determine the order of growth in Problem 831.

## The linear bound and the regular polygon

* J. Matoušek, *Lectures on Discrete Geometry* (2002), §4.1, Exercise 8 on p. 50, <https://doi.org/10.1007/978-1-4613-0039-7_4>. Part (a) asks for a deduction from a circle incidence bound. Either the set determines a cubic number of circles or a line or circle contains a positive fraction of the points. Part (b) already attributes the linear lower bound with both global exclusions to Elekes, answering a question of Balog. Part (c) asks for a linear example.
* G. Elekes, *On the number of distinct radii of circles determined by triples and on parameters of other curves*, Studia Scientiarum Mathematicarum Hungarica **40** (2003), 195–203, <https://doi.org/10.1556/sscmath.40.2003.1-2.17>. The publisher's abstract gives the order of growth as linear, <https://api.crossref.org/works/10.1556/sscmath.40.2003.1-2.17>. E. Hertel's review, Zbl 1049.52015, also specifies noncollinear triples and both exclusions, <https://api.zbmath.org/v1/document/_search?search_string=doi%3A10.1556%2Fsscmath.40.2003.1-2.17>.
* P. Brass, W. Moser and J. Pach, *Research Problems in Discrete Geometry* (2005), §6.2, Problem 5 (Balog), p. 273, <https://doi.org/10.1007/0-387-29929-7_7>. They ask for the minimum, give the regular $`(n-1)`$-gon with its center as a potentially optimal or nearly optimal configuration and credit Elekes with the lower bound. Their wording allows the saving of one radius for $`6\mid n`$.

## Which unit-circle theorem is needed?

For each positive radius we need a uniform upper bound on the number of **different circles** through at least three of the points, with no restriction on collinearity or concyclicity. The unrestricted solution of Erdős Problem 104 gives $`o(n^2)`$. A single circle through $`n-1`$ points already accounts for $`\binom{n-1}{3}`$ triples.

Epoch AI reports a GPT-6.2 Astra solution in its 10 December 2026 release, <https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/README.md> and <https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e104-whdfr7opnptbfl90/Erdos104.erdos_104/Submission/Spec.lean#L27-L47>. See also <https://erdosproblems.ai/wiki/problems/discrete_geometry/E0104>.

Our input is the unrestricted Lean theorem from ThVerg's project. The project credits OpenAI Codex and Anthropic's Claude agents under the repository owner's direction, <https://github.com/ThVerg/erdos-98-101-102-104-588-655-lean/blob/1b01ca07fdb61abe11e07cf935e28b5179f5e9cf/README.md#provenance>. The companion manuscript, *A subquadratic bound for three-rich unit circles*, 12 December 2026, Theorem 1.1, states the same conclusion, <https://raw.githubusercontent.com/ThVerg/erdos-98-101-102-104-588-655-lean/1b01ca07fdb61abe11e07cf935e28b5179f5e9cf/papers/erdos104-unit-circles.pdf#page=1>.

* The official definitions count unit circles through at least three points and take the supremum over sets of exactly $`n`$ points, <https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/104.lean#L45-L63>. This supremum bounds every such count since the counts are bounded by $`\binom n3`$, one determining triple per circle.
* The solution and statement comparison are at <https://github.com/ThVerg/erdos-101-102-104-588-655-lean/blob/124784027553f41569eba2469c57f79dae1ee258/Proofs/Erdos104.lean#L6272> and <https://github.com/ThVerg/erdos-101-102-104-588-655-lean/blob/124784027553f41569eba2469c57f79dae1ee258/Checks/Erdos104.lean>. Open Math Agents merged the proof, <https://github.com/lefttosolve2/open-math-agents/pull/269990>.
* The earlier compilation and axiom check are recorded at <https://github.com/1337isnot1337/solved-conjectures/pull/2426#issuecomment-7715173750> and <https://github.com/1337isnot1337/solved-conjectures/blob/069eb2ce11791a0eb651c93c2cdb44ddb9ec9ec5/docs/verification/prior-art-audit-20261214/lean-credit.md#a-resolved-parent-question>. We rely on that record. A later [Lean formalization](FORMALIZATION.md) of the circumradius argument takes this theorem as a hypothesis.

Scaling by the reciprocal of each occurring radius preserves the point count and distinctness of circles. Plasma AI already recorded the division by the maximum unit-circle count in general position, <https://erdosproblems.ai/wiki/research/geometric_configuration_interfaces/circumradii>. Here the number of distinct circles can fall far below $`\binom n3`$. This is why the proof treats lines and circles carrying many points separately.

## Distances on a circle and Fishburn's problem

Peter Fishburn studied how few distinct intervertex distances force the vertices of a convex polygon to belong to a regular polygon. See *Convex polygons with few intervertex distances*, Computational Geometry **5** (1995), 65–93, Proposition 1, p. 66, <https://doi.org/10.1016/0925-7721(94)00020-V>. Fishburn's interwoven polygons use two concentric circles of different radii. Here the two polygons in the stability example lie on one circle and we adjoin its center. The earlier eventual solution for distances is due to jeanfelixM, <https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md>. The source comparison for a later proof records that priority, <https://github.com/1337isnot1337/solved-conjectures/blob/472d0713ad04bb6f6c10fd71ba83c5ff7b4afd41/results/fishburn-polygon-rigidity/sources.md#earlier-proof>.

For $`m`$ points already on a circle, K. Momihara and M. Shinohara use Kneser's addition theorem to obtain a sharp criterion for regular containment. If the number $`d`$ of chord lengths is less than $`\lfloor 3\lceil m/2\rceil/2\rfloor`$ and $`m\ge4`$, the points belong to a regular polygon of order $`2d`$ or $`2d+1`$. See *Distance Sets on Circles*, American Mathematical Monthly **124** (2017), 241–254, <https://doi.org/10.4169/amer.math.monthly.124.3.241> and Momihara's summary at <https://imsarchives.nus.edu.sg/oldwww/Programs/016combin/files/koji.pdf#page=1>.

Here the outer angles in turns form $`A`$ and $`D=A-A`$. Pairing opposite differences gives the two formulas

```math
d=\left\lfloor\frac{|D|}{2}\right\rfloor,
\qquad
R(P)=\left\lceil\frac{|D|}{2}\right\rceil-\mathbf 1_{1/3\in D}.
```

The first counts chords among the outer points. The second counts circumradii after adding the center. A diameter counts as a chord, but with the center its endpoints form a collinear triple. A third-turn chord gives a triangle with the center whose radius already occurs on the outer circle. The proof therefore works directly with $`|D|`$. Two steps in this part have explicit precedents.

* The overlap proof that $`|D|\lt3m/2`$ forces a subgroup appears in jeanfelixM's one-radius argument, <https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md#L33-L39>.
* The count $`|D|\ge (2-1/k)m`$ for $`k`$ classes modulo rational turns appears in the later proof by OpenAI Codex and Cinna Davis, <https://github.com/1337isnot1337/solved-conjectures/blob/472d0713ad04bb6f6c10fd71ba83c5ff7b4afd41/results/fishburn-polygon-rigidity/proof.md#L233-L244>. Section 7 of the circumradius proof retains the contribution from all rational differences to analyze equality.

## Checks on the geometric reduction

**Inversion.** The line bound used in §2 is M. S. Payne and D. R. Wood, *Progress on Dirac's Conjecture*, Corollary 16, <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p12/pdf#page=8>. It counts spanned lines containing at most three points. After deleting the pole, a line through two or three image points and avoiding the pole gives a circle with exactly three or four original points. This bounds the multiplicity in the sum over poles by four, independently of all other circles. Removing up to $`n-1`$ lines through the pole before counting gives the factor $`n-392`$.

**Incidences.** The method of placing two parameter-dependent values on a Cartesian product goes back to Elekes. See Matoušek's account of Purdy's problem on pp. 48–49, <https://doi.org/10.1007/978-1-4613-0039-7_4>. In §3 only full lines, nonsingular parabolas and nonsingular ellipses are needed. They are connected. The axis cuts may leave empty strips, avoid all grid coordinates and need no transversality assumption. A curve visits at most as many open cells as it has pieces after cutting. Within a cell, counting five-element subsets requires distinct curves, so the multiplicity checks in §§4–5 precede the use of the bound.

**Exceptional points.** With two points off a line, the functions $`f,g`$ coincide exactly for a reflected pair. With equal abscissas and unequal squared heights, the containing line of the parametrized ray has nonzero intercept. Using the full line preserves all required incidences. On a circle, inversion at a noncentral point off the circle works inside as well as outside. The offset can vanish, in which case the extra coordinate zero suffices. For distinct parameters in $`[0,\pi)`$ the determinant is nonzero. The coordinate maxima are taken on the entire ellipse, so restricting the sites to that half-open interval costs no symmetry assumption.

The line argument concerns the simultaneous images of the polynomials $`f(u)f(t)`$ and $`g(u)g(t)`$, a setting also treated by Y. Jing, S. Roy and C.-M. Tran, Theorem 1.3, <https://arxiv.org/pdf/1910.04904#page=3>. For related estimates after taking logarithms see S. Stevens and A. Warren, Theorem 5, <https://arxiv.org/pdf/2102.05446#page=3>. The circle expression is rational in the tangent half-angle parameters. Relevant work on such images includes G. Elekes and L. Rónyai, <https://doi.org/10.1006/jcta.1999.2976>, and M. Huicochea, Theorems 1.1 and 1.4, <https://arxiv.org/pdf/1904.06226#page=2>. The direct incidence estimate here only needs superlinear growth in these two cases. We claim no improvement to general image-size bounds.

## Checking equality and the range of stability

A full $`m`$-gon with its center gives at most $`(m+1)/2`$ radii. Thus the inverse theorem needs only $`B=1`$ for the minimum. The line costs at least $`n-5`$, and the centered case gives $`|D|\le m+3\lt3m/2`$ for large $`m`$. The six offsets of $`b(6q+j)`$ from $`3q`$ are $`-1,1,1,1,2,3`$. The next block starts with offset $`2`$ and every later entry is larger than $`2`$. This explains both the tie at $`j=4`$ and the saving at $`j=5`$. The density argument is needed for the converse, since the table permits arbitrary deletions of the prescribed size.

For the second minimum, the exclusion covers every finite order of regular polygon. An irrational relative rotation prevents the remaining outer points from lying in any one such polygon. The proof of the equality cases for $`k`$ rational classes requires $`k`$ fixed as $`m`$ grows. The bound that excludes all $`k\ge3`$ is uniform. At $`12\mid m`$, two complete rotated polygons of order $`m/2`$ with an irrational turn between them give equality at the real boundary $`3m/4-1`$. This example establishes sharpness of the strict inequality. No classification of all sets at that boundary is needed.

## Scope of the source check

The search covered the original question, Balog's formulation, both “triples” and “triplets” in the title of Elekes's paper, distinct radii and circumradii, regular containment, the unit-circle problem and the earlier distance results above. We found no earlier statement of the eventual exact minimum with its equality cases or of the full inverse theorem for arbitrary sets under the two global exclusions. The full text of Elekes's article was unavailable, so the comparison uses the abstract, reviews and subsequent book treatment. The search does not establish priority.
