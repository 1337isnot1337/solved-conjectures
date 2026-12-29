# Finiteness of Newtonian central configurations

**Six positive masses in the plane, checked 29 December 2026.** [Tejasvi Singh Tomar’s earlier paper](https://hexagonmath.org/pdf/2611.00377v2#page=1) treats generic masses. [Vamshi Jandhyala](https://hexagonmath.org/pdf/2612.09344v1#page=1) includes all masses with largest at most four times smallest, as well as five equal masses and an arbitrary sixth. [Tomar’s all-mass paper](https://hexagonmath.org/pdf/2612.10692v1#page=1) claims finiteness up to similarity for every positive six-tuple, including the exceptional cases of our generic statements at that body count. The question for arbitrary body count is broader.

[Section 10](https://hexagonmath.org/pdf/2612.10692v1#page=48) names the Lean theorem for all masses. The author reports individual file checks and explains that the full argument also depends on the records of earlier calculations and custom checks of how the files fit together. We have not replayed the formalization.

Research in progress at https://github.com/1337isnot1337/solved-conjectures/issues/3048 . The question in https://www.proofatlas.ai/open-problems/#problem-finiteness-of-central-configurations-for-the-n-body-problem-n-4 asks for finitely many shapes for each body number at least four and every fixed positive mass vector, or a counterexample. Smale's problem 6 concerns planar relative equilibria, https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/SmaleProblems1998.pdf#page=8 .

The 22 June 2003 AIM notes attribute problem 24 to Rick Moeckel and Marshall Hampton, https://web.archive.org/web/20260511122513id_/https://aimath.org/WWN/varcelest/varcelest.pdf#page=6 . The question there gives no planar restriction. All results below concern the plane. They leave the question for every fixed choice of positive masses open even in that dimension.

## Planar mass hypersurfaces

The generic theorem of Liu and Liu, https://arxiv.org/abs/2612.21783 , covers each homogeneous hyperplane containing a positive point. Here is a partial extension to nonlinear mass relations in the signed planar equations.

**Quadratic case.** Take any real quadratic form of rank at least three vanishing at a strictly positive mass vector. There is generic finiteness on its zero set except possibly for a rank-four relation of the form

```math
 \left(\sum_{i\in A}m_i\right)\left(\sum_{i\in B}m_i\right)=
 \left(\sum_{i\in C}m_i\right)\left(\sum_{i\in D}m_i\right)
```

on pairwise disjoint nonempty groups of bodies. Generic finiteness allows a further proper algebraic exceptional subset of each hypersurface. We do not prove infinitude on the displayed relations.

The first step at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/quadrics.md restricts the possible coefficient graphs to signed triangle-free graphs by tests in three and four mass variables.

An independent internal reader checked the proof of this consequence at SHA-256 `2d7257da6b69ae7c8f995c2d542dedbf02dd030a91361fd35b39fc8d943bc90c`. The reading covered the irreducibility, coefficient constraints and rank arguments against the three- and four-label tests below.

The second step at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/pole-count.md counts poles on a hypothetical solution curve. The reader checked the contact argument, equality in the divisor sum and probability comparisons at SHA-256 `68d8e9eee3d4cb459dc061b482ff25680aec1e11ba8b901a0b9a60a319341875`.

The third step at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/six-labels.md uses the equality case for two coefficient edges of the same sign. A simultaneous valuation for three edges gives a graph with two independent cycles. Its branching vertices cannot accommodate both column contacts forced by the pole count. The same argument with unequal mass weights excludes an induced four-vertex path.

The internal reader checked this final step at SHA-256 `c1343cf08b5a6e8027cacbf57bdc763092fc83f144d89d340d6fe2de7382f913`. The check included the transcendental residue, the ordinary forest, the cycle space argument, the contradiction by divisors and the induced path extension.

## The remaining product

**Up to eight bodies.** On the individual equality $`m_1m_2=m_3m_4`$ there is generic finiteness for $`4\le N\le8`$. This result concerns four individual masses, with the other masses free. We have no corresponding bound for general products of sums.

For the individual equality $`m_1m_2=m_3m_4`$ a further necessary condition is at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/rectangle-inertia.md . On a hypothetical solution curve, the product of the six distances on these labels must be constant. At a pole of the weights exactly two of the distances vanish, sharing a body, and each has twice the order of each of the other four poles. The argument uses a second expression for the inertia and two estimates for the centre of the four bodies.

The internal reader caught an incorrect inference from a fine residue to a coarse one. I replaced it by a direct subclass count at the coarser valuation. The reader checked the corrected argument at SHA-256 `b8755036d9b79e6335d63a66acae395d495a6acffc69b8e9914861f03490ec63`.

The final count at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/endpoint-count.md uses two coordinate partitions whose classes meet in at most one body. Four additional bodies do not suffice to support the selected cycle. The internal reader checked the case split and the final use of the full valuation at SHA-256 `7ad7e28c7ff53c7253539257becb119a10c307284686b9a71a75eee1a716f415` conditional on the preceding inputs.

## Prescribing three masses

The three-mass criterion at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/three-prescribed.md gives generic finiteness for any number of additional masses after prescribing three masses subject to explicit arithmetic conditions. It covers the triples (2,3,7) and (1,1,3). It applies to the signed complex equations in the plane. An infinite signed family need not contain physical solutions, since the latter require positive distances.

Liu and Liu's preprint https://arxiv.org/abs/2612.21783 treats every hyperplane through the origin containing a positive point. We use their valuation, depth graph and subclass equations. With three unit masses a surviving ordinary cycle gives a triangle. The triangle and the cycles through the centre give separate obstructions. Multiplying the coordinate residues on a cycle through the centre is what forces a square monomial in the prescribed masses.

An independent internal reader checked the written proof with SHA-256 `de57b11dce12052b7184deaf3e2d6a15aa9192ffb384a02fc5d861e40bb70066` on 27 December 2026. The reading covered the site balances, cycle restriction, both triangle cases, reduction of the parallel auxiliary pair, the signed product, examples and passage to the generic fibre. It did not include a priority determination or a formal proof.

The corollary at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/exceptional-triples.md uses all three choices of the distinguished pair. Up to common scaling, the test leaves two families of triangle curves and at most $`8(3N(N-1)+1)^2+1`$ further points. The same reader suggested the monotonicity argument and the application of Li, Rojas and Wang, https://arxiv.org/pdf/math/0212178#page=2 . They checked the revised proof of isolation and the resulting count at SHA-256 `63208b24cd3ce79bad8b449e11d6b1f1c577e2096d658fd7c9175fae742e1cb6`. I adjusted spacing and moved the display outside its list after that reading.

The extension to nonlinear mass hypersurfaces is at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/triple-faces.md . It restricts the irreducible factors of the lexicographically least coefficient obtained by keeping three mass variables. An infinite generic fibre requires factors from a list of subset sums, quartics and sextics. The internal reader checked the residue identities, the complex monomial relations, lifting at multiple roots and the nonlinear example at SHA-256 `5a82a4b976cae6d1437e922b599334b24726d9a94456143ecd0077e17e9cc64a`. I then moved the displays outside the list for GitHub rendering.

In all of these arguments one may change the normalizing pair. For a new pair $`ij`$, multiply the first coordinate column by $`r_{ij}/z_{ji}`$ and the second by its inverse. The metric and force equations are preserved and every distance is nonzero. Switching back gives the inverse on the normalized slices.

## Two further tests for mass relations

The two-variable projection at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/steep-faces.md treats lower edges of a Newton polygon with sufficiently unequal coordinate weights. It gives a numerator bound and, except at one ratio, a factorization test. The internal reader checked the interval overlaps, parity, unique cycle and residue product in the proof at SHA-256 `750b3c93daeb0f8b94ebae64e25bc75b4da7792f87dd9024e3391ef2b4e028f0`.

The four-label test at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md separates the coordinate classes at a fixed depth. This gives a restriction on the roots of an edge polynomial, extended to five retained labels at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/five-label-cycle.md . For example the test gives generic finiteness on $`m_1m_2=2m_3m_4`$ in every body number from four on. It does not decide the case $`m_1m_2=m_3m_4`$. The internal reader checked the lifting, the ordinary-cycle exclusions and the final product at SHA-256 `5fee852f301dcf8e24fea71cc71270ad99a4ea284439d9030830083dd72eef62`, then the triangle, rectangle and body graph arguments at `b47a86ef81abc8c401503814ee9979309896f41d7547e7b5004078f0fd7c8b34`. The three-mass and four-label proofs received only TeX operator and spacing fixes after review.

## Checks

The finite test at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/check_endpoint_count.py enumerates compatible partitions with four outsiders, choices of used classes, supported sign counts and the final two-edge orders. The valuation inequalities are proved in the text.

The Python check at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/check_three_prescribed.py uses exact fractions. It checks the example criteria for six body counts, signed incidence products on five labels and the square-class implication on 729 ordered triples. Run with Python 3, without third-party packages. These are finite tests. The proof for arbitrary body number is written only.

The companion check at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/check_body_cycles.py enumerates balanced sign assignments on the pairs of four and five ordered labels. It tests the necessary conditions used to rule out ordinary cycles. It does not check the valuation construction or the final argument with auxiliary edges.

The check at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/check_three_components.py enumerates the 203 set partitions on six labels in each column. It checks the ordinary-cycle sign obstruction and the finite consequences of the contact restrictions. The four-label argument and the restriction on contacts between pairs are mathematical inputs.

The exact interpolation check at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/check_inertia.py tests the inertia expansion on all pairs of basis arrays. It uses three rational values of each probability, sufficient for bidegree at most two in each variable.

## Source checks

The open target includes the exceptional sets left by generic theorems. Recent five-body work includes https://doi.org/10.4007/annals.2012.176.1.10 , https://arxiv.org/abs/2610.16107 and https://arxiv.org/abs/2610.13100 . See https://hexagonmath.org/2611.00485v1 for the signed-distance issue and https://arxiv.org/abs/2610.23329 for work on six bodies. Generic results for arbitrary body number include https://doi.org/10.5281/zenodo.24371245 and the Liu and Liu preprint above.

**Five positive masses.** [Chih-Yao Wu, version 2](https://hexagonmath.org/pdf/2610.00467v2#page=1) also addresses the exceptional masses for five bodies in the plane. [Tejasvi Singh Tomar, version 2](https://hexagonmath.org/pdf/2611.00394v2#page=2) reports a Lean proof of the five-body statement, including the inputs used from the singular-diagram method. These are additional sources for one body count. We did not rerun the external proof checker.

I checked two apparent all-mass solutions. Step 4 of Section 6.3 of https://doi.org/10.5281/zenodo.19336167 applies an invalid principle about a real analytic function of several variables that is constant along a critical curve. The function $`f(x,y)=x^2`$ has a whole critical line. The separate revision https://doi.org/10.5281/zenodo.21294720 leaves three conditions unproved. Only metadata was accessible for https://doi.org/10.5281/zenodo.23576138 . The search included preprints, bibliographic records, citations, indexed formalization projects, the repository and its issues. It cannot rule out overlapping inaccessible or unindexed work.
