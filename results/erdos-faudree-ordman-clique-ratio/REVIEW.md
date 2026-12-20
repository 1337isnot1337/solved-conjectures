# Sources, attribution and verification of the ratio theorem

The [theorem](PROOF.md) answers the ratio part of
[question 66 in Chung's survey](https://fanchung.ucsd.edu/wp/ramsey_survey.pdf#page=14).
The [UCSD Erdős archive](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html)
asks for a **strict** inequality on infinitely many orders.
[Erdős, Faudree and Ordman, Example 1](https://www.renyi.hu/~p_erdos/1988-04.pdf#page=4)
([1988 article](https://doi.org/10.1016/0012-365X(88)90197-5))
gave the earlier construction behind the bound $`1/64`$.
The question compares the cost of partitioning all edges exactly with
the cost of allowing overlaps. Even a cover of bounded size can have
exponentially many different membership types. The result fixes the
leading constant over **all** simple graphs and shows it is attained
in the strict formulation.

## Attribution

This is work in Cinna Davis's Solved Conjectures project, tracked
in [issue 990](https://github.com/1337isnot1337/solved-conjectures/issues/990).

- The [26 November reduction](https://github.com/1337isnot1337/solved-conjectures/commit/fdd8d72ab2e9264b43d9e317af730498cb2c80c9)
  supplies the changed sizes in the construction, the profile program
  and the rounding using [Pippenger–Spencer](https://doi.org/10.1016/0097-3165(89)90074-5).
  The [stars](https://github.com/1337isnot1337/solved-conjectures/commit/b49b297000b57b1cf8de8aa119f6fcd85b564a71),
  [square](https://github.com/1337isnot1337/solved-conjectures/commit/1c01799a4506b60ef5ed48eb387fe8d5e195b9d9),
  [three covers](https://github.com/1337isnot1337/solved-conjectures/commit/5c03a27741c8ae5b64e720e5eb8a1708ffa503d0)
  and [capped scores](https://github.com/1337isnot1337/solved-conjectures/commit/e2fe7927aefb4d2885a92e44f4c47594fcee8ae8)
  also come from the November series.
- Codex obtained the [path estimate](https://github.com/1337isnot1337/solved-conjectures/commit/1923d96a6a6991e3b33c56eb5e71e1beb56f9bd1)
  and [overlap refinement](https://github.com/1337isnot1337/solved-conjectures/commit/39cd85d7bae51b010e273330a6a55f365b99ca0c)
  on 11 December. The [partial submission](https://github.com/1337isnot1337/solved-conjectures/pull/1429)
  records that argument for at least nine covers. This is the same
  target, counted once.
- OpenAI Codex and Cinna Davis, 12 December 2026. The
  [local charge](https://github.com/1337isnot1337/solved-conjectures/blob/6934ce7728b44da636ea619339afd8f366235d8f/research/erdos-faudree-ordman-clique-partition-ratio/ENERGY.md), [packing](PACKING.md), [matching](MATCHED.md)
  and [two-scale estimate](SLOPE.md) lead to the new bounds for
  [six](SIX.md), [four](FOUR-SQUARE.md) and [five](FIVE.md) covers.
  The last case uses a distribution on cliques in each neighborhood
  and a diagonal surplus for pairs of triples. No separate priority
  claim is made for general tools used in the proof.

## Bounded search for an earlier resolution

I revisited the [11 December source record](https://github.com/1337isnot1337/solved-conjectures/blob/1923d96a6a6991e3b33c56eb5e71e1beb56f9bd1/research/erdos-faudree-ordman-clique-partition-ratio/RATIO-SOURCES.md)
on 12 December. The search included author names, the title and DOI,
the archive and survey formulations, edge clique cover and partition
in both orders, the quotient in symbols, and the constants.

- [arXiv:2608.11536](https://arxiv.org/abs/2608.11536) and
  [Ning, arXiv:2609.20305](https://arxiv.org/pdf/2609.20305#page=2)
  concern the **difference**. Ning separates the ratio question.
  A large difference can coexist with normalized ratio tending to
  zero when the cover number grows. [Bounded simplicial defect](https://arxiv.org/abs/2609.20871),
  [problem 81](https://www.erdosproblems.com/81) and
  [problem 1017](https://www.erdosproblems.com/1017) treat restricted
  families or bounds on the partition number. The
  [strict gap example](https://github.com/rjwalters/lean-genius/pull/34742)
  only needs the partition number to exceed the covering number.
  Chung's number 66 is internal to the survey.
- I checked citing titles and available abstracts through Semantic
  Scholar, Crossref metadata, DataCite including deposit records,
  arXiv, the Hexagon and Palomar registries, author and problem pages,
  and indexed forum, social and personal-repository searches.
  The earlier OpenAlex search reported 27 citing records. The fresh
  citing-works query was rate limited. Abstracts were sometimes absent.
- Checks also covered the Omega tracker and its 2,918 problem files at
  [dd4a3fcb](https://github.com/the-omega-institute/trureturing/tree/dd4a3fcb55b9e5ceecff046e3e05198f78d6da36/Problems),
  Principia Math, Lee Marshall's results, formal-conjectures, Mathlib,
  Open Math Agents, the Justin Sun Prize, the OpenAI manuscript index,
  Math Discoveries, graph-theory-AI, open-problems-catalog,
  count-ex-machina, AIxiv, Erdős problem indices and Wikipedia's list.
  I checked both permanent branches and the issue and PR matches.
  I found the prior work under 990 and 1429, with no previous catalogue
  entry for this exact result.

I found no earlier determination of the sharp constant. This is a
bounded negative finding. Indexing and repository searches are
incomplete, especially for recent or privately circulated work.

## Mathematical self-review

- The finite lower bound retains its linear term. Adding isolated
  vertices extends the lower limit to every order without relying on
  strictness after padding.
- Discard zero limiting masses before dividing by edge counts.
  Fix the cutoff before rounding. Conditional expected degrees are
  asymptotically uniform within each profile pool. The limiting dual
  uses bounded entries on the retained rows. Restricting to a support
  preserves every needed inequality, including repeated types.
- For the rectangle estimate, independence is needed for the two
  sampled pairs. Either cross entry separately has the product law.
  Common neighbors contribute zero to the relevant middle-edge sum.
  The ordered path estimates are converted to half quadratic forms.
- At four and five covers the mass maximization takes place for a fixed
  feasible score matrix. Stationarity applies only to active rows.
  Truncation for these row estimates raises scores. The clique bounds
  continue to use the original scores except where the required finite
  profile constraints are separately checked.
- The local inequalities allow repeated positions in each list. The
  allocation arguments bound each ordered off-diagonal charge and its
  reverse, and count the diagonal separately. Label permutations
  act on the whole template. Deleting inactive neighbors can only
  decrease the nonnegative demands used in the final comparisons.

## Finite checks and limits

In the [three-cover proof](SIMPLEX-CERTIFICATES.md), a floating-point
linear program proposes primal coefficients. Exact rational scaling,
residual edge charges and a matrix check certify each simplex. The
original run records 96,635 leaves. The [star check](verify_star.py)
uses rational arithmetic. The [square check](verify_triangle_free.py)
uses the GMP version of cddlib for vertex enumeration. As with other
computer-assisted steps, the correctness of the implementation and
its dependencies matters.

The four- and five-cover stationary tests use numerical proposals for
linear program multipliers. The checks use nonnegative integer
multipliers and bound the residuals, including on subdivided simplices.
For six and five covers the interval tests enclose entire rectangles.
Sampling only guides subdivision. The [packing](packing.py) and
[slope](slope.py) tables are checked by integer inequalities.
The [rectangle test](verify_rectangles.py) is an additional arithmetic
check of 91,125 instances. The proof of the general rectangle bound
is in [the argument for large covers](PROFILES.md).
Run the [combined verifier](verify.py) with assertions enabled, using
[these dependencies](../../docs/verification.md#clique-partition-ratio).

Self-reviewed under the [owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).
The theorem uses computer-assisted inequalities. No independent
mathematical review or external refereeing is claimed. The [Lean formalization](FORMALIZATION.md) now covers both bounds.
