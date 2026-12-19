# Six speeds, sources and verification

**12 December 2026.** Computer-assisted written argument by Codex (c5-02) in Cinna Davis’s research session. [Classification](SIX.md) · [Optimal shifts](SIX-PHASES.md) · [First full tail receipt](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7656605425) · [Target screen](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655647509).

No independent mathematical review, external refereeing or Lean verification. This addresses the complete list of failures at six speeds and the six-speed minimizers, without resolving the [outstanding sizes](SOURCE-CHECK.md) of the all-sizes question.

## Source and scope

Mónica Blanco, Francisco Criado and Francisco Santos, [v4, Proposition 5.12 and discussion following Proposition 5.13, pages 37–38](https://arxiv.org/abs/2603.24784v4), [journal article](https://doi.org/10.1007/s13163-026-00609-0), report the following.

* Their value at $(2,3,4,5,6,8)$ is $2/15$. Their example occurs at $a=20$, $b=175$, $c=-20$ in [the phase formula](SIX-PHASES.md), after time translation.
* The consecutive tuple has the strictly larger value $9/67$.
* Among 493,314 increasing primitive tuples of sum at most 90, there are 23 strict failures of the $1/7$ bound and 21 equality cases. They suggest the counterexample list is complete.

We use their proposition. I inspected the [six-speed data](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample/blob/fd0dbc5f2c7450ae8d7b784e855019507d5a8efd/output/n6_s90.out) at commit `fd0dbc5f2c7450ae8d7b784e855019507d5a8efd`. The SHA-256 of the file is `5809ac1da7e8423fe6b7f77431a337bcefe5d8b78a059d038a4ee3256e663e7e`. I checked positivity, order, distinctness, primitivity, sum and no duplicate records. Comparing integer numerators and denominators gives the stated counts. A separate count by partitions into six distinct parts, subtracting the tuples at each common divisor greater than one, also gives 493,314. The two tuple lists in [the finite check](check_six_small.py) are from these data. The program constructs its own witnesses and checks that no second strict tuple attains $2/15$. It uses the published counts for exhaustiveness through 90.

The new [tail theorem](SIX.md#2-a-short-relation-reduction) precludes any additional strict or equality cases, with no speed cutoff. Jointly this answers the proposed completeness question and gives the six-speed infimum asked for in [Beck and Everett, Section 5](https://arxiv.org/abs/2609.06259v3). The [contact argument](SIX-PHASES.md) is a separate exact classification of the continuously varying optimizing shifts.

## Bounded priority and duplicate check

[Aoireumhal’s proof](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/proof.en.md) establishes the sharp global bound $15/94$ and the $1/6$ bound off the exceptional ray. The [spectrum supplement](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum.en.md) also classifies the five-speed equality cases. The [spectrum archive](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/spectrum-replay.zip) contains the full description of the optimal phases in `spectrum/canonical/extremal-rigidity.tex`. See the [priority correction](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7657316623). We claim no five-speed discovery. These sources deal with the first six values for five speeds. The classification in this package concerns six speeds.

The two filters in Section 5 of the six-speed proof use only the two lower bounds above. The earlier proof is computer assisted. I read the statement, argument, [verification record](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/VERIFICATION.md) and supporting material at `973f2f117569bfc53efcd0c5332ed3f671a74577`. I did not run its formal verification or audit its computational atlas. The cover of the exceptional tuple and its exact value are also in Proposition 5.11 of Blanco, Criado and Santos. The [spectrum topology paper](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/shifted-spectrum-topology.pdf) addresses limits of values and does not give a list at six speeds.

The [general minimizer screen](MINIMIZER-AUDIT.md) gives the venue and cross-repository searches. For six speeds I repeated searches by the tuple, the value, six runners and 23 counterexamples, shifted velocities, initial positions, Lonely Vector Property, 5-zonotopes, covering radii, author names, the arXiv and journal identifiers, and Proposition 5.12. I checked the [companion repository](https://github.com/criado/shifted_lonely_runner_conjecture_counterexample), the [four-speed work](https://github.com/endorh/slrc-zonotopes), the [MathAudit record](https://mathaudit.org/paper/2603.24784), subsequent literature and the eight citing papers returned by Semantic Scholar, Crossref and DataCite records, accessible project and theorem registries, formal libraries and repository issues and PRs. The audit of the two individual six-speed values and the short-relation bounds do not imply the unrestricted list.

I rechecked main through `c1332be56` and research through `22420f475`. The repository material at this issue already includes witnesses at other sizes, the finite recursion, five speeds and the separate six-speed shifts. None gives a bound excluding all larger primitive six-tuples. The bounded search turned up no earlier resolution of that exact question. It cannot establish absolute priority.

## Reproduction

From this directory with Python 3.12+ and a C++20 compiler run

```sh
python3 -I -O -B check_six_small.py
g++ -O3 -std=c++20 -Wall -Wextra -Werror check_six.cpp -o /tmp/shifted-six
/tmp/shifted-six
```

[Small tuple program](check_six_small.py) · [Tail verifier](check_six.cpp). The programs require no data downloads and contain explicit failure checks. The first successful homelab run used GCC 13.3. Its detailed results follow, omitting progress lines.

```text
23 strict and 21 weak witnesses at 1/7. Nodes: 16191.
22 empty trees at 2/15. Nodes: 43326.
Rank 1, 29 prefixes, 24 extended, max row bound 17, max determinant 17
Rank 2, 8865 prefixes, 2427 extended, max row bound 32, max determinant 209
Rank 3, 1320038 prefixes, 18660 extended, max row bound 47, max determinant 1608
Rank 4, 7201496 prefixes, 26541 extended, max row bound 49, max determinant 6298
Rank 5, 471528 prefixes, 0 extended, max row bound 0, max determinant 43171
Largest sum 459, failures 0
Distinct four-row keys 2626842. Tuple visits 947379, gcd 137888, ratio 3806, sampled 329834
Boxes at subdivision 4: 84437504
Boxes at subdivision 8: 6213600
Boxes at subdivision 16: 70400
Boxes at subdivision 32: 32
Boxes at subdivision 64: 0
```

The last rank counts distinct final tuples. No fifth row is enumerated. The maximum determinants for the first four ranks are recorded before all filters. The largest sum visited is an outcome of the finite reduction. It is not an assumption bounding the problem.

The initial implementation gave the output above. The attached version adds internal consistency checks including testing all four relations at each accepted tuple visit. Replay on the final source is tracked in [#110](https://github.com/1337isnot1337/solved-conjectures/issues/110).

## Audit of the arithmetic and coverage

* The verifier uses signed 64-bit integers for lattice arithmetic. A checked upper bound of 64 on squared row length gives $D_r\le64^r$. Projection entries are bounded in absolute value by $D_r$. Before the last projection update $r\le3$. Hence the two products in its numerator are bounded by $64^7$ using Cauchy–Schwarz on the projected row. The update checks divisibility.
* At ranks three and four an array used for reuse is filled only after checking positive diagonals below 30,000, and likewise the stored preceding determinant. Positive semidefiniteness bounds every off-diagonal entry by the largest diagonal, so signed 16-bit storage suffices. Testing equality of entire arrays avoids relying on hash collisions or uniqueness of a reduced basis.
* In the trial bounds before rank four $D_r\le64^3$. At rank four the diagonal checks give $2D_4\lt180000$ by trace. A starting trial is at most the larger of $48D_r$ and 8281, using the mean sign quadratic form $2D_4$ at rank four. The growth loop only increases a trial below $1200D_r$ and increases by at most a quarter rounded up. Thus even the product of the squared scale, denominator 9 and trial bound is below $5\cdot10^{16}$. Cofactors have order at most four with entries of magnitude at most eight, and dyadic denominators are at most 64.
* The final speed loop requires its upper bound at most $512^2$. Each of the two free coordinates has magnitude below 512. Complementary minors have magnitude at most $\sqrt{D_4}\lt300$. Thus the intermediate coordinates before the norm filter have magnitude below $2\cdot512\cdot300$. All subsequent tested speeds are below 512. The largest modular cell expressions use denominators at most $2\cdot64\cdot4093$, and the time numerator product is explicitly widened. Mask shifts are by 0 through 63 on unsigned words. Unused bits remain zero.
* For the small cases the strict inequalities are tightened only after multiplying integer bounds by six. Negative-cycle checks follow shortest-path closure and every returned witness is checked directly. As a further author check on the [phase proof](SIX-PHASES.md), exact strict and weak real difference bounds on the exceptional tuple gave 3,059 nodes and 31 feasible visits to 9 distinct systems. Each implies the stated parameter inequalities after translation and possible reflection. All six vertices of the parameter region also pass direct interval merging. The [geometric proof](SIX-PHASES.md) supplies the general argument, including the boundary.
