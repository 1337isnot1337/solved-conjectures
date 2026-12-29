# Fixed-radius Moore gaps — sources and audit

[Proof](PROOF.md) · [Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415)

## Precise question

For **each fixed** integer $`k\ge3`$, as the degree $`d`$ tends to infinity, must the excess at girth $`2k+1`$ and the defect at diameter $`k`$ grow without bound? We obtain a positive power of $`d`$ in both problems. The new cases here are $`k=4`$ and all $`k\ge6`$.

[Eze and Jajcay, Analogues of Bermond–Bollobás conjecture for cages yield expander families, pp. 142–143](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=5) discuss the fixed-girth versions immediately after BB1–BB3. In these versions girth is held fixed while degree varies. Our first theorem rules out bounded excess even along an infinite subsequence of degrees for each odd girth from seven on. It applies also to minimum degree. The original printed BB2 and BB3 fix the degree and let girth grow. We make no claim about that order of quantifiers.

[Garbe, An improved Moore bound for girths seven and eleven, arXiv:2611.26037v1](https://arxiv.org/abs/2611.26037v1), Theorems 1.1–1.4, already proves power bounds on both sides at $`k=3,5`$. The weaker questions asking only for unboundedness somewhere in the two-parameter family were therefore settled before this work. [Henriksson](https://doi.org/10.5281/zenodo.24235473) also proves a growing defect for diameter three. [Cames van Batenburg and Korsky](https://arxiv.org/abs/2608.03965) establish the limiting relative order for every fixed diameter.

Garbe's [discussion on pp. 20–21](https://arxiv.org/pdf/2611.26037#page=20) explains the obstruction at $`k=4`$ for the shifted determinant method and the difficulty in treating arbitrary radii. The nonbacktracking walk polynomials, spectral clustering viewpoint and the use of integrality have extensive prior history. Our argument takes the discriminant of each irreducible **factor**, then takes traces of selected factors jointly. It never assumes that a Moore polynomial, or a polynomial obtained by shifting it by an eigenvalue of an auxiliary graph, is irreducible.

## Prior-work check on 11 December 2026

[Millions, Lower bounds for cages of girth nine and ten](https://doi.org/10.5281/zenodo.24795495) excludes excess two at girth nine for large degrees and excess four at girth ten. [Filipovski and Alam](https://arxiv.org/abs/2612.09916) treat excess two at girth seven. The [finite computations](https://generalised.si/research/moore-bound-defect-two) on defect two concern specific small defects and finite degree ranges. [Less is Moore](https://arxiv.org/abs/2610.04815) concerns diameter two. These results and the constructions of large graphs at specific parameters have different scopes.

The screen used the paper identifier and its citations, author names, Moore bound, bounded excess and defect, degree–diameter, cages and fixed girth. It included arXiv, the [author's page](https://www.cs.cas.cz/~garbe/), Semantic Scholar, DataCite including Zenodo, Palomar, Hexagon, the Omega problem and issue index, Google DeepMind Formal Conjectures, Open Math Agents, the Justin Sun Prize, the graph-theory-AI indexes, Mathlib, 10m-u, Count-ex-Machina, Lee Marshall's results, the OpenAI mathematics index, MathDiscoveries, aiXiv, the Erdős problem lists and indexed web and repository results. I checked the problem files and backed-up solutions at [Principia Math tree a1b3371](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9). No prior resolution of the stated general fixed-radius problem surfaced. This is a bounded search. OpenAlex was rate-limited, some site requests returned access errors, some large repository listings were truncated, and title or index searches cannot rule out an implication inside an unrelated paper.

Before the claim, I checked this repository at main `2f6d08539` and research `2b403096f`, including open and closed work and the project mail and reservation search. Other matches used the Moore bound in proofs of unrelated assertions or studied the degree-57 question. The recheck at research `1d262523c` found no duplicate.

## Later classification at distance two

[Nidhal Mghirbi and Seth Douglas, Theorem 1.1](https://zenodo.org/records/25543056/files/excess_defect_two.pdf#page=1), [22 December](https://doi.org/10.5281/zenodo.25543056), report a classification for every degree at least three and depth at least two. They list four graphs with excess two at odd girth and five with defect two for diameter. Our [fixed-radius estimates](PROOF.md) bound how quickly the gap grows with the degree, for each fixed radius in their range. They do not give this finite classification.

## Verification

The [Lean verification](README.md#lean-verification) covers the graph bounds. The original written arguments were checked by their author and have no external referee report. The following checks were made by the author of the argument.

- At diameter $`k`$, two arcs of length at most $`k-1`$ can both be prolonged by any edge avoiding their two last edges. This is why the deficit argument works through cycles of length $`2k-2`$.
- The derivative ratio in (2) has positive sign. The root shift has negative sign. The first $`k`$ moments start at exponent zero and the omitted principal eigenvalue contributes vanishingly after normalization.
- In (5) differences are taken only within a single irreducible factor, whose roots are simple in characteristic zero. Factor multiplicities enter only when forming the convex combination.
- The limiting coefficients in the convex combination may be irrational. The integrality argument uses rational vectors in the symmetric intersection of the span, with coefficients cleared **before** taking limits. The factor polynomials may change with the degree. Only the degrees and cluster counts in the bounded positions have to stabilize.

Run `python3 -B check.py` from this directory with assertions enabled. The standard-library script checks the polynomial derivative identity and endpoint path moments at radii 3 through 32, and compares the recurrence to direct walk enumeration on three graphs. It is a finite consistency check. The proof does not use its output.

## Even girth and the question of Biggs and Ito

[Biggs and Ito, Graphs with even girth and small excess, Math. Proc. Cambridge Philos. Soc. 88 (1980), 1–10](https://doi.org/10.1017/S0305004100057303) explicitly raise two possibilities across pp. 1–2. The [even-girth proof](EVEN.md) addresses the first one, where the fixed girth is even and outside $`\{4,6,8,12\}`$. Their second question restricts to positive excess at girths six, eight and twelve and is answered here at eight and twelve only. We use their Theorem A for bipartiteness. For the rational approximation step at girths from fourteen on we use [Roth, Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300000644).

The connection with the spectrum of a matrix of missing endpoints has precedents in the even-girth literature, including [On Bipartite Cages of Excess 4](https://doi.org/10.37236/6693) and [On the non-existence of antipodal cages of even girth](https://doi.org/10.1016/j.laa.2018.02.010). [Improved Lower Bounds for the Orders of Even Girth Cages](https://doi.org/10.37236/6015) gives unboundedness under an additional structural condition. [New lower bounds for the order of cages](https://doi.org/10.1016/j.procs.2025.10.335) treats particular parameters. The [girth-ten work of Millions](https://doi.org/10.5281/zenodo.24795495) rules out excess four for sufficiently large degree. None of these supplies the unrestricted limit at every fixed even girth in the 1980 question.

The additional 11 December screen used the source DOI and title, Biggs and Ito, even girth, girth ten, excess, and cage terminology. It included the 36 records returned by the Semantic Scholar citation query, DataCite, arXiv, Palomar, Hexagon, the project, formalization and problem-repository searches, and the MathDB and solution files. I found no earlier resolution of the full statement. Rate limits continued on OpenAlex. These are bounded priority checks.

I also screened positive excess with girth eight, twelve and their numeral forms, and bipartite Moore defect with fixed diameter, including arXiv, DataCite, Palomar, Hexagon and repository searches. The recheck of the project on 11 December included main `68cd93d75`, research `318b4dbbc` and open and closed GitHub work. The other matches involved the unrelated use of a Moore bound for chord density or powers of line graphs.

For bipartite defect, [Pineda-Villavicencio (2011)](https://doi.org/10.1007/s10801-010-0266-0) covers defect two at diameters at least four. [Feria-Purón and Pineda-Villavicencio](https://arxiv.org/abs/1010.5651) study defect at most four. The new statement here is an unbounded lower bound for positive defect at **every fixed** diameter at least four as the degree tends to infinity, with explicit logarithmic growth in the three smallest cases. It does not cover all degrees at a given defect. The girth and bipartite diameter conclusions are presented as one result because the argument after the tree count is common.

### Even-case audit

- In the bipartite diameter count, extending the two arcs of a short cycle makes disjoint pairs of walks. Even when several pairs have the same endpoint, each pair forces at least one surplus walk. The resulting girth bound suffices to ensure entries at most one at all lower levels.
- For (9) only the product of the **nonzero** eigenvalues is used. The rank in this estimate can be much smaller than the order. The polynomial degree grows with the row sum, and the absolute row-sum estimate in (10) pays for this growth.
- At $`m=3,5`$ both principal directions are in the image of $`E`$ for positive gap. The determinant is taken on a rational subspace. No bound on the multiplicity of a single nonzero eigenvalue is assumed.
- At $`m=4`$, the principal eigenvalue of $`Y`$ is removed before factoring, leaving an integral characteristic polynomial. In the small-degree product the sign cancels on the larger cluster. The split at $`\log z`$ makes the total normalized nonlinear trace small even compared with $`N/(1+a)`$. The comparison with (9) is on the complement of the exceptional eigenspace and pays an error of at most $`27(1+\sqrt5)/100+o(1)`$ relative to its dimension.

Run `python3 -B check_even.py` in this directory. It counts nonbacktracking walks directly, tests commutation, checks the numerator identity in Section 4 and verifies both identities in (13). The cycles include negative, zero and positive signed excess for each of $`h=4,5,6`$. The [70-vertex Harries graph](https://mathworld.wolfram.com/HarriesGraph.html) supplies cubic tests at $`h=4,5`$. These are consistency checks of finite identities.
