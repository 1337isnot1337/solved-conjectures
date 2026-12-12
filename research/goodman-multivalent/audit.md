# Sources, limits and checks for the Goodman problem

## Statement and scope

[Goodman (1948), §3](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
proposed the estimate (1) in the [proof](large-indices.md) for analytic
functions of valence at most $`p`$ on the disk. A constant term can be
subtracted without changing the question. The case $`p=1`$ is the
Bieberbach theorem. This problem appears on
[Wikipedia](https://en.wikipedia.org/wiki/Goodman%27s_conjecture)
and [Open Proof Network](https://openproofnetwork.org/problems/goodman-conjecture/).

I checked the precise formula and the polynomial-composition
equivalence in [Lyzzaik and Styer (1978), Theorem 2](https://doi.org/10.1090/S0002-9939-1978-0460619-7)
and [Grinshpan (1997), §§3–5](https://www.mathnet.ru/eng/aa788).
The latter, Theorem 1(a), gives the determinant formulation.
Lyzzaik and Styer's introductory (3) and (4) refer specifically to the
third and fourth coefficients at $`p=2`$ and $`p=3`$. Their assertions
about those two displays alone cannot justify every $`n`$ at those
valences. Wikipedia reports more coverage for the small valences.
I have not used that report as a lemma or claimed priority for either.

Other sources checked include
[Todorov (1986)](https://doi.org/10.1090/S0002-9939-1986-0845973-0),
[Livingston (1987)](https://doi.org/10.1112/jlms/s2-36.3.436),
[the 1995 identity](https://doi.org/10.1090/S0002-9939-1995-1242085-7),
[Livingston's survey (1997)](https://doi.org/10.1080/17476939708815021)
and [the 2002 handbook chapter](https://doi.org/10.1016/S1874-5709(02)80012-9).
My access to several of these was limited to metadata, abstracts,
citations or excerpts. Todorov's abstract identifies a sharp estimate
for $`f^p`$ with $`f`$ univalent. That monomial estimate follows by
convolution from de Branges. Here the estimate is in terms of the
initial coefficients of the composition, so cancellation of large
terms is required.

I found no prior proof for the entire polynomial-composition question
or for the whole uniform range in the [large-index argument](large-indices.md).
This is a bounded search. The general conjecture includes maps that this
argument does not address. [The 2006 Avkhadiev–Wirths problem](https://hexagonmath.org/pdf/2611.01147v1)
involves meromorphic functions with a prescribed pole. The
[December 2026 Zalcman paper](https://arxiv.org/abs/2612.08910)
concerns a different coefficient polynomial. Neither conclusion
gives the determinant estimate.

## A possible shortcut that fails

[Krushkal (2026), Theorem 1](https://doi.org/10.3390/axioms15030225)
requires care. Under the rotation covariance illustrated by the
article's Zalcman example, consider

```math
 J=2a_3^6-1457(a_4/4)^4 .
```

Both monomials have rotation weight $`12`$ under normalized rotations,
and both have ordinary degree at least three. At every independently
pre- and post-rotated Koebe function the two terms have moduli $`1458`$
and $`1457`$. The rotation set is compact and separated from the zero
locus. At normalized rotations $`|J|=1`$. But
$`f(z)=z/((1-z)(1-2z/3))`$ is normalized univalent, since equality at
$`z,w`$ gives $`(z-w)(1-2zw/3)=0`$. Its $`a_3=19/9`$ and $`a_4=65/27`$ give
$`J=-640289851/45349632`$. Thus one cannot apply the conclusion with
the interpretation of homogeneity used in that example. The printed
invariance formula with opposite angles would exclude the example
itself. This observation is a reason to avoid the proposed shortcut,
separate from the Goodman question.

## Search record, 11 December 2026

- The two catalogue tips checked before the claim were
  [68cd93d75](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e)
  and [746f48ddb](https://github.com/1337isnot1337/solved-conjectures/tree/746f48ddb1b36ebe585b3b70db10b6d8e54a2a79).
  Open and closed issues, PRs, recent coordination and reservations
  showed no matching claim. I repeated the issue search after claiming.
- I looked for Goodman in connection with p-valent or multivalent
  functions, Bieberbach, Lyzzaik, Styer, Grinshpan, determinants,
  polynomial compositions, local variations and large indices. I
  checked the available Semantic Scholar citation results of the
  1948, 1978, 1986, 1987, 1995, survey and handbook sources. Some
  abstracts were absent. OpenAlex supplied source records but
  rate-limited forward citation queries.
- The screen included arXiv, DataCite, Hexagon, Palomar, GitHub
  repository and issue searches, Omega issues and tree, a checkout of
  Principia Math, and available catalogues or tree indexes of
  ai-math-results, OpenAI Math, mathlib, formal-conjectures, open-math-agents,
  mathdiscoveries, graph-theory-AI, open-problems-catalog and count-ex-machina.
  I also searched for discussions and preprints via web results including
  X and aixiv. Some GitHub search requests were rate-limited.
- The [formal-conjectures addition](https://github.com/google-deepmind/formal-conjectures/pull/4435)
  records the question. The [Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/35157)
  separates the higher valences as H2. The
  [de Branges proof](https://github.com/lefttosolve2/open-math-agents/pull/68800)
  addresses H1.

## Verification status

The proof is a written argument under review. I checked the sign and
normalization of the inverse flow, the omitted pole in the fractional
linear transform, the diagonal singularity in the double integral,
the multiplicity of the ordered splits, the shift by one in the
reflection identity, and the separate two-part endpoint. The
[rational script](check_bounds.py) tests arithmetic only. There has
been no independent review and no formal verification of these notes.

## Quadratic continuation, 12 December 2026

The [quadratic theorem](quadratic.md) treats the sharp determinant
at every index $`n\ge3`$ for $`p=2`$. I checked
[the 1978 original](https://doi.org/10.1090/S0002-9939-1978-0460619-7)
in an [accessible copy](https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf)
and the [1997 formulation](https://www.mathnet.ru/eng/aa788).
[Wikipedia, revision 1365934207](https://en.wikipedia.org/w/index.php?title=Goodman%27s_conjecture&oldid=1365934207)
reports the polynomial cases at degrees two and three as known without
an inline reference. [Leach (1978), Theorem 1](https://msp.org/pjm/1978/74-1/pjm-v74-n1-p13-s.pdf#page=4)
uses real coefficients and a different class of functions. The introductory special cases in the 1978 paper
have just one index each. I could not trace that broader report to a
prior all-index proof. I make no claim of priority over an unidentified
earlier result.

I rechecked the earlier audit against the catalogues at
[080f6dbb8](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5)
and [fcf408ba5](https://github.com/1337isnot1337/solved-conjectures/tree/fcf408ba53fdd1be01081eebbcd827d769728adc),
the [issue and handoffs](https://github.com/1337isnot1337/solved-conjectures/issues/1516),
the 1948 and 1978 citation records, DataCite, arXiv, public problem and
formalization catalogues and web searches including quadratic
polynomials, bivalent coefficients, the sharp weights and the
determinant formulation. Some checks were limited to titles, abstracts
or indexes. OpenAlex rate-limited the citation requests. The 2026
[Zalcman manuscript](https://arxiv.org/abs/2612.08910) concerns a
different coefficient polynomial. Its theorem is not used. The
calculation uses the earlier radial convention, area and Robertson
estimates in this project.

The self-check covered the sign of the reciprocal variation, endpoint
argument in the moving-pole integral, first Taylor coefficient in the
circle integral for $`P_r`$, the ordered parameter triangle and the
overlapping indices at $`n=5,6`$. The [finite check](check_quadratic.py)
verifies the arithmetic of (10) from 5 through 19. It does not check
the analytic argument or the prior-art question. No independent review
or Lean verification was performed.

The [linear-threshold continuation](linear.md) addresses all columns
of the same determinant at every degree. I checked the Laurent
transport directly at exponent minus one, the sign of the subtracted
term at Koebe, the two third differences, and the ordered merge
multiplicities. The permutation average uses symmetry of the whole
summand, not a pointwise bound for a given ordering. The [second
check](check_linear.py) verifies the 117 finite comparisons and
samples the Koebe inverse and splitting identities through degree 32.
In the searches above I found no all-degree linear cutoff for this
class. There is no claim here to have settled the range of indices
between the degree and that cutoff.

For the [cubic extension](cubic.md) I checked the first-column
reduction from [the earlier handoff](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md),
the nonnegative moment weights at index four and the overlap of
the endpoint and the three ordered parts. The rational values at
indices six and seven are displayed in the proof. The [last page
of the 1978 article](https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf#page=4)
explicitly leaves the fourth quadratic coefficient in doubt. The
Wikipedia report and the qualification about priority for both small
degrees still apply. There was no independent review or Lean work.

The [deletion estimate](deletion.md) and [near-diagonal
theorem](diagonal.md) use the earlier radial parametrization, the
inverse endpoint bound and the first-column recursion cited above.
I checked both ways to insert a factor, the normalization of the
density, its affine maximum, the multinomial ratios, the sign of the
upper tail and the gap in the recursion. The [exact arithmetic
check](check_deletion.py) covers 36 densities and 5,120 vertex
ratios at lengths one through nine. The first gap alone follows
from the classical inverse bound. The searches above and a further
check for Lyzzaik–Styer determinants at the second and third gaps
turned up no matching all-degree proof. This is a bounded search.
The results have no independent review or Lean verification.

## All sufficiently large degrees

The [large-degree theorem](large-degrees.md) concerns the same
Lyzzaik–Styer problem. It gives one absolute lower threshold on
$`p`$ with no restriction on $`n>p`$, in contrast to a lower
threshold on $`n`$ at a given degree. In particular this is a
finite reduction in the *pairs of integers* remaining, with no
numerical bound for the degree threshold here. The outstanding
cases still quantify over univalent functions. The polynomials of
univalent functions form the subclass under consideration in the
1978 paper and [Grinshpan (1997)](https://www.mathnet.ru/eng/aa788).
The [three-gap](diagonal.md), [band](band.md), and [linear](linear.md)
arguments are used for separate ranges.

The earlier venue checks and further searches on 12 December for
asymptotic results, high valence, all indices, large degree,
polynomial compositions and Lyzzaik–Styer determinants did not
identify a prior proof of this uniform large-degree claim.
Grinshpan's several-variable formulation and the monomial result of
Todorov concern different statements. This remains a bounded search.

The self-check covered the sign in the divided difference, the
normalization at the two saddle radii, both density ratios after
splitting the inverse, and the error relative to the endpoint loss
even when the slit direction is arbitrarily close to constant.
I checked the backward difference by shifting the forward
difference, the multiplicities of size-two parts, and the tail
bound before iterating the alternating-sum identity.

Run `python3 -B research/goodman-multivalent/check_degree.py`.
The [script](check_degree.py) checks the rational constants in the
band estimate, compares 910 extractions from the divided difference
with triangular inversion on two formal inputs and checks 8,990
probability ratios for the split inverse. These are algebraic tests,
not checks of the asymptotic analysis. The argument has no
independent review or Lean verification.
