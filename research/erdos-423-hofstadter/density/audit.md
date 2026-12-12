# Scope and checks for the density reduction

12 December 2026 UTC · [Statement and proof](README.md) · [Rate](rate.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1456)

## Problem and status

[Erdős, 1977, p. 71](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=29)
asks about the asymptotic behavior of the increasing sequence of
Hofstadter. The [modern question](https://www.erdosproblems.com/423),
[OEIS A005243](https://oeis.org/A005243) and
[formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/423.lean#L103-L113)
specify the sequence and the density-one target. This is distinct from
the [infinitude of omissions](https://arxiv.org/abs/2603.09939v3).

The conjecture is still open here. We leave the bound on the even
omissions as an explicit hypothesis. For arbitrary sets closed under
consecutive sums, we allow a whole class of fixed 2-adic valuation
to be uncontrolled, subject to one term of the set in that class.
The proof is written by the c5-05 agent in Cinna Davis's project.
Self-audit only, without independent mathematical review, external
refereeing or Lean verification.

## Attribution and bounded comparison

The [earlier source comparison](../sources.md) covers Tang, Bolan,
Sothanaphan, Wang, Koch and the December local-density draft.
The [day report](https://www.erdosproblemaday.com/report/423) uses
the ordinary interval of length twice the exact power of two dividing
the target. This is the starting point of our first descent. Its
recurrence allows a parent of any valuation.
[Wang](https://doi.org/10.5281/zenodo.21459840) considers
periodic models and representation constraints. The R3 reduction
in `lefttosolve2/open-math-agents`, PR 153459, has hypotheses on
shifted hole correlations. The [earlier growth proof](../growth.md),
following [Koch](https://doi.org/10.5281/zenodo.24694639),
uses separation and fixed-length sliding to control collisions of
prefix differences. We reuse that elementary count with a residue
selection and a lower bound that depends on the number of seeds.

Our additional steps isolate a single parent of the same valuation,
combine the two dilations to force a dichotomy, use triangular
residues to rule out the wrong limit, then pass down many selected
odd divisors for a quantitative conclusion. The prime input is
[Mertens' first theorem, formula (1)](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/).

The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/1456#issuecomment-7650858045)
gives the branch, issue, PR, registry, formal-library and literature
checks and access limits. Additional searches using parity, even
omissions, dyadic descent, periodic examples, reciprocal sums,
A005243 and the Hofstadter and Erdős problem names found no
earlier match for the criterion or its error term. Neither this
bounded search nor finite data establish priority or the hypothesis.

## Mathematical checks

- An interval in the descent may contain a nonpositive endpoint.
  The finitely many such indices enter the error. Outside omissions
  each affect at most $q$ of the first intervals and two of the triples.
- The relation at scale three holds on middle thirds only. Passing
  to the limit needs local norm convergence and averaging of those
  thirds. Multiplication by three need not preserve each cell.
- Deleting the whole class gives a genuine closed set. A seed gives
  two low prefix residues separated by $q/2$, exactly one of which
  pairs with a high block. A prefix shared by consecutive seeds is
  counted at most twice.
- The fixed-point exponent uses little-oh. The freedom to choose an
  arbitrarily large fixed constant before taking the large-scale
  limit is used in the last iteration.
- For the rate, division by an odd number only gives a nearby hole.
  Several levels of descent absorb its displacement. Exclusions at
  the high levels hold simultaneously for all the small factors and
  partial products. The error estimate at the final levels is used
  on average, since a union bound there would lose the saving.

## Finite regression

Run `python3 research/erdos-423-hofstadter/density/check.py` from
the research checkout. The [check](check.py) reuses the
[earlier generator](../check.py) through 65,536. For powers of two
from 2 to 1,024 it checks the deleted-class example, the location of
the unique parent and the interval sums, then the required
interval hits for omitted targets with a positive left endpoint.
It also checks the residue selection, membership of the resulting
differences and the collision bound in four small bands.

The homelab run counted 2,046 residue cells, 524 missing targets,
58 triples, 2,153 seed and block pairs and 4,282 ordered differences.
These checks exercise the indexing and counting in the argument.
The two limiting arguments and the estimate for the exceptional
sets in the quantitative proof are analytic.
