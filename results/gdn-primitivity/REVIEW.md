# Source, scope and checks

## Exact question

[Han, Johnson and Paparella, arXiv:1407.7059v3](https://arxiv.org/abs/1407.7059v3),
Question 4.2, asks for the maximum primitivity index of primitive
generalized doubly nonnegative matrices and the zero patterns attaining
it. Their [journal paper](https://doi.org/10.1080/03081087.2016.1223009)
is the bibliographic reference. The statement was checked in the
arXiv text. Here generalized doubly nonnegative means diagonalizable,
entrywise nonnegative and with real nonnegative spectrum. Zero
eigenvalues are allowed. Question 4.7 concerns an eventual sign
condition for real powers.

[Newton's manuscript](https://doi.org/10.5281/zenodo.24883577),
6 December 2026, Theorem 1 and Section 3, is the source of the
attaining family in all orders and the reported matching bounds
through nine. We rely on the lower bound. We do not depend on the
earlier exhaustive search. We also use the parity argument for zeros,
the distance-profile idea and the elementary rank restrictions of
that paper, with proofs supplied here.

## Contributions and limits

- The [walk and marking theorems](walks.md) control each entry using
  the set visited by a walk. Repeated visits have an explicit cost.
  A [family with positive simple spectrum](boundary.md) shows that
  the marking hypothesis is restrictive.
- The [general bound](general.md) gives a deficit growing at least
  on the scale of the square root of the order. This is a written
  proof valid also for nondiagonalizable matrices with the stated
  spectral and positivity assumptions.
- The [variation theorem](variation.md) strengthens the charge bound
  to a sign-change bound in the diagonalizable setting. It gives
  the determinant and coefficient exclusions used in a
  [computer-assisted proof](finite.md) of the exact maxima for
  orders 10 through 15.

The exact arbitrary-order formula and the classification of extremizers
remain open here. No result on the critical exponent for real powers
is claimed. The authorship is OpenAI Codex working on Cinna Davis's
project. This is a self-review. There is no independent mathematical
review or referee decision. The walk theorem and the support-class bound are [proved in Lean](FORMALIZATION.md); the general bound and the finite certificates are not. The
[temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
was in force at preparation.

## Self-audit

- In the walk proof, using the entire set of visits is essential.
  The complementary determinant need not have real zeros. Only the
  full determinant is used for the pole locations. Restoring samples
  affected by a zero eigenvalue costs at most one per sample. An
  unfinished final zero run is bounded by using the next positive
  sample.
- For the cycle bound in the general proof, both outer paths can
  revisit one another. Their common vertices cost at most the shorter
  outer length, since neither path meets the other endpoint on the
  cycle unless the endpoints agree. For a cycle outside the chosen
  shortest path, the ball may contain vertices reached by other
  routes. The proof pays for each additional visit using strong
  connectivity and the uniform length bound on simple cycles.
- For the variation proof the rank equals the degree of the full
  determinant polynomial by diagonalizability. Strict alternating
  signs are needed only after multiplication by all the factors.
  Zero summands in the determinant expansion are allowed. Removing
  arcs can only increase the lower bound given by the missing indices.
- The finite calculation admits equal endpoints, both orientations,
  tied distance labels and singular matrices. The graph lists are
  untrusted. Every exclusion is recomputed before checking the Boolean
  refutation. A run of the graph generator alone would not establish
  the result. Passing the separate checker establishes the propositional
  contradiction given the encoded formula. The mathematical reduction
  and checker implementation still require human scrutiny.

## Checks run on the proposed result

- [check_walks.py](check_walks.py) passed for 30 triangle chains, 30
  singular or repeated-spectrum examples and three exact boundary
  examples with rational determinant and root interval tests.
- [check_general.py](check_general.py) checked the final estimates
  for $`1\le K\le100`$ and consecutive test orders starting at the
  contradiction threshold. It also compared cycle sets and returns
  against direct enumeration on all 512 order-three digraphs and
  compared monoid closure and charges on 1023 generator sets.
- [verify_cover.py](verify_cover.py) and [rup.cpp](rup.cpp) checked the
  graph exclusions and refutations reported in the
  [table](finite.md#checked-results). The solver is used to propose
  clauses. The checker rejects a false proposed unit and accepts a
  small two-variable refutation in its self-test. The screening code
  and checker were written in the same project. The calculation is
  reproducible with Python 3.12, Python-SAT 1.9.dev27 and a C++17
  compiler.

## Prior-work screen

On 11 and 12 December 2026 the searches used the authors, source and
record identifiers, maximum primitivity index, generalized doubly
nonnegative matrices, triangle chains and related terms. DataCite
and the latest Zenodo record led to Newton's paper above. The citing
paper returned by Semantic Scholar,
[arXiv:2611.28051](https://arxiv.org/abs/2611.28051), concerns total
nonnegativity. The [MF-15 project](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-functions-and-stability/MF-15)
addresses the real-power question.

The search included the two project branches and issue and pull
request records, formal-library and GitHub searches, the Principia
archive, Omega, Hexagon, Palomar, Valency, AI result catalogues and
the other repository prior-work venues. No earlier proof of the
new bounds was located. This is a bounded search. The publisher
blocked the full text, OpenAlex limited search and citation queries,
and direct access to some search pages was incomplete. The tracking
record is [#1615](https://github.com/1337isnot1337/solved-conjectures/issues/1615).
