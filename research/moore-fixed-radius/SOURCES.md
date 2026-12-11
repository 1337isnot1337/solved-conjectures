# Fixed-radius Moore gaps — sources and audit

[Proof](PROOF.md) · [Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415)

## Precise question

For **each fixed** integer $`k\ge3`$, as the degree $`d`$ tends to infinity, must the excess at girth $`2k+1`$ and the defect at diameter $`k`$ grow without bound? We obtain a positive power of $`d`$ in both problems. The new cases here are $`k=4`$ and all $`k\ge6`$.

[Eze and Jajcay, Analogues of Bermond–Bollobás conjecture for cages yield expander families, pp. 142–143](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=5) discuss the fixed-girth versions immediately after BB1–BB3. In these versions girth is held fixed while degree varies. Our first theorem rules out bounded excess even along an infinite subsequence of degrees for each odd girth from seven on. It applies also to minimum degree. The original printed BB2 and BB3 fix the degree and let girth grow. We make no claim about that order of quantifiers.

[Garbe, An improved Moore bound for girths seven and eleven, arXiv:2611.26037v1](https://arxiv.org/abs/2611.26037v1), Theorems 1.1–1.4, already proves power bounds on both sides at $`k=3,5`$. The weaker questions asking only for unboundedness somewhere in the two-parameter family were therefore settled before this work. [Henriksson](https://doi.org/10.5281/zenodo.24235473) also proves a growing defect for diameter three. [Cames van Batenburg and Korsky](https://arxiv.org/abs/2608.03965) establish the limiting relative order for every fixed diameter.

Garbe's [discussion on pp. 20–21](https://arxiv.org/pdf/2611.26037#page=20) explains the obstruction at $`k=4`$ for the shifted determinant method and the difficulty in treating arbitrary radii. The nonbacktracking walk polynomials, spectral clustering viewpoint and the use of integrality have extensive prior history. Our argument takes the discriminant of each irreducible **factor**, then takes traces of selected factors jointly. It never assumes that a Moore polynomial, or a polynomial obtained by shifting it by an eigenvalue of an auxiliary graph, is irreducible.

## Prior-work check on 11 December 2026

[Millions, Lower bounds for cages of girth nine and ten](https://doi.org/10.5281/zenodo.24795495) excludes excess two at girth nine for large degrees and excess four at girth ten. [Filipovski and Alam](https://arxiv.org/abs/2612.09916) treat excess two at girth seven. The [finite computations](https://generalised.si/research/moore-bound-defect-two) on defect two concerns specific small defects and finite degree ranges. [Less is Moore](https://arxiv.org/abs/2610.04815) concerns diameter two. These results and the constructions of large graphs at specific parameters have different scopes.

The screen used the paper identifier and its citations, author names, Moore bound, bounded excess and defect, degree–diameter, cages and fixed girth. It included arXiv, the [author's page](https://www.cs.cas.cz/~garbe/), Semantic Scholar, DataCite including Zenodo, Palomar, Hexagon, the Omega problem and issue index, Google DeepMind Formal Conjectures, Open Math Agents, the Justin Sun Prize, the graph-theory-AI indexes, Mathlib, 10m-u, Count-ex-Machina, Lee Marshall's results, the OpenAI mathematics index, MathDiscoveries, aiXiv, the Erdős problem lists and indexed web and repository results. I checked the problem files and backed-up solutions at [Principia Math tree a1b3371](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9). No prior resolution of the stated general fixed-radius problem surfaced. This is a bounded search. OpenAlex was rate-limited, some site requests returned access errors, some large repository listings were truncated, and title or index searches cannot rule out an implication inside an unrelated paper.

Before the claim, I checked this repository at main `2f6d08539` and research `2b403096f`, including open and closed work and the project mail and reservation search. Other matches used the Moore bound in proofs of unrelated assertions or studied the degree-57 question. The recheck at research `1d262523c` found no duplicate.

## Verification

The arguments are written proofs. No independent review, external refereeing or Lean verification is claimed. The following checks were made by the author of the argument.

- At diameter $`k`$, two arcs of length at most $`k-1`$ can both be prolonged by any edge avoiding their two last edges. This is why the deficit argument works through cycles of length $`2k-2`$.
- The derivative ratio in (2) has positive sign. The root shift has negative sign. The first $`k`$ moments start at exponent zero and the omitted principal eigenvalue contributes vanishingly after normalization.
- In (5) differences are taken only within a single irreducible factor, whose roots are simple in characteristic zero. Factor multiplicities enter only when forming the convex combination.
- The limiting coefficients in the convex combination may be irrational. The integrality argument uses rational vectors in the symmetric intersection of the span, with coefficients cleared **before** taking limits. The factor polynomials may change with the degree. Only the degrees and cluster counts in the bounded positions have to stabilize.

Run `python3 -B check.py` from this directory with assertions enabled. The standard-library script checks the polynomial derivative identity and endpoint path moments at radii 3 through 32, and compares the recurrence to direct walk enumeration on three graphs. It is a finite consistency check. The proof does not use its output.

## Even girth and the question of Biggs and Ito

[Biggs and Ito, Graphs with even girth and small excess, Math. Proc. Cambridge Philos. Soc. 88 (1980), 1–10](https://doi.org/10.1017/S0305004100057303) explicitly raise two possibilities across pp. 1–2. The [even-girth proof](EVEN.md) addresses the first one, where the fixed girth is even and outside $`\{4,6,8,12\}`$. Their second question restricts to positive excess at girths six, eight and twelve and is outside our conclusion. We use their Theorem A for bipartiteness. For the rational approximation step at girths from fourteen on we use [Roth, Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300000644).

The connection with the spectrum of a matrix of missing endpoints has precedents in the even-girth literature, including [On Bipartite Cages of Excess 4](https://doi.org/10.37236/6693) and [On the non-existence of antipodal cages of even girth](https://doi.org/10.1016/j.laa.2018.02.010). [Improved Lower Bounds for the Orders of Even Girth Cages](https://doi.org/10.37236/6015) gives unboundedness under an additional structural condition. [New lower bounds for the order of cages](https://doi.org/10.1016/j.procs.2025.10.335) treats particular parameters. The [girth-ten work of Millions](https://doi.org/10.5281/zenodo.24795495) rules out excess four for sufficiently large degree. None of these supplies the unrestricted limit at every fixed even girth in the 1980 question.

The additional 11 December screen used the source DOI and title, Biggs and Ito, even girth, girth ten, excess, and cage terminology. It included the 36 records returned by the Semantic Scholar citation query, DataCite, arXiv, Palomar, Hexagon, the project, formalization and problem-repository searches, and the MathDB and solution files. I found no earlier resolution of the full statement. Rate limits continued on OpenAlex. These are bounded priority checks.

### Checks specific to girth ten

I checked the projection argument separately. The principal eigenvalue is removed before factoring. The characteristic polynomial stays monic integral, and the excluded eigenvalue divided by $`Nz`$ tends to zero. The product in Section 3.1 uses the sign that cancels on the more numerous cluster. Thus the normalized imbalance tends to zero uniformly over nonlinear factors, even with repetitions of factors. In Section 3.3, small **nonzero** eigenvalues of the shifted integer matrix cannot accumulate positive mass at zero. The polynomial approximation is used at fixed degree first, before shrinking the excluded interval. No uniform polynomial approximation to a discontinuous indicator is assumed.

Run `python3 -B check_even.py` in this directory. It computes the missing endpoint sets by enumeration and compares them with both expressions in (9). Four cycles and the [70-vertex Harries graph](https://mathworld.wolfram.com/HarriesGraph.html) exercise the zero and nonzero cases. This check is independent of the proof.
