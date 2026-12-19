# Goodman's conjecture, sources and verification

This earlier note records one stage of the [all-degree result](all-degrees.md).

[Result](README.md) · [Quadratic case](quadratic.md) · [Linear cutoff](linear.md)

## The problem and the subclass

[A. W. Goodman (1948), Section 3](https://doi.org/10.1090/S0002-9947-1948-0023910-X)
proposed the bound on the [landing page](README.md) for analytic
functions of valence at most $`p`$ in the unit disk. A constant term
can be subtracted without affecting the claim. At $`p=1`$ this is
Bieberbach's theorem. The proofs here use the coefficient and odd
square-sum inequalities proved by
[de Branges](https://doi.org/10.1007/BF02392821), the exterior area
theorem and [radial Loewner theory](inverse.md).

The formula and the polynomial-composition question are stated in
[Lyzzaik and Styer (1978), Theorem 2](https://doi.org/10.1090/S0002-9939-1978-0460619-7)
and [Grinshpan (1997), Section 4](https://www.mathnet.ru/eng/aa788).
The 1978 paper's introductory (3) and (4) are the cases $`n=3,p=2`$
and $`n=4,p=3`$. [Leach (1978), Theorem 1](https://msp.org/pjm/1978/74-1/pjm-v74-n1-p13-s.pdf#page=4)
has a real-coefficient hypothesis and uses a different class.
[Todorov (1986)](https://doi.org/10.1090/S0002-9939-1986-0845973-0)
gives a monomial estimate. Controlling a polynomial in terms of its
first coefficients requires additional cancellation.

[Wikipedia, revision 1365934207](https://en.wikipedia.org/w/index.php?title=Goodman%27s_conjecture&oldid=1365934207)
reports the polynomial-composition cases at degrees two and three
as known without an inline citation. I could not trace the broader
all-index report to a proof in the references. No priority claim
about these small degrees is made. The principal advance here is an
estimate at every index and in every column for all sufficiently
large degrees, reducing the polynomial case to finitely many pairs
of indices.

## Bounded prior-resolution search, 12 December 2026

The [research audit](https://github.com/1337isnot1337/solved-conjectures/blob/57ab2cc0deb0b68b369504c9321026344aaa4ca1/research/goodman-multivalent/audit.md)
records the sources, including the 1997 survey and 2002 handbook
chapter. I repeated searches by name, statement, coefficient weight,
bivalent and multivalent maps, univalent polynomial compositions and
the Lyzzaik–Styer determinant. These included Semantic Scholar
citations, arXiv, DataCite, Hexagon, Palomar, the authors' publication
records and the public theorem and AI-proof repositories in the
[venue list](../../docs/prior-art-venues.md). Some checks were by
title, abstract, path or index. OpenAlex rate-limited forward searches
and direct AMS PDF access was restricted. I checked the 1978 text
through an [accessible copy](https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf).

The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/pull/4435)
and [reduction to higher valences](https://github.com/lefttosolve2/open-math-agents/pull/35157)
do not supply this estimate. The
[Avkhadiev–Wirths problem](https://hexagonmath.org/pdf/2611.01147v1)
concerns a meromorphic function with a prescribed pole. The
[Zalcman manuscript](https://arxiv.org/abs/2612.08910) treats a
different polynomial in the coefficients. I found no earlier general
linear threshold or complete solution. This search cannot establish
priority.

The checks of both project catalogues and open and closed issues and
PRs led to [issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516).
There is no second solved entry for the determinant or the quadratic
special case.

## Provenance and checks

Cinna Davis's project, with AI research contributions via OpenAI
Codex. The [original research argument](https://github.com/1337isnot1337/solved-conjectures/commit/e9b836673b84184da19f6e468d6adcf34fb24ab0)
supplied the inverse transport, splitting method and an earlier cubic
cutoff. The [quadratic proof](https://github.com/1337isnot1337/solved-conjectures/commit/a631be424f4158eccf6c51460e85fe6e67e976f2)
and [linear threshold](https://github.com/1337isnot1337/solved-conjectures/commit/57ab2cc0deb0b68b369504c9321026344aaa4ca1)
are the 12 December continuation by worker c2-01.

I checked the sign of the reciprocal variation, the change of argument
in the moving-pole integral, the linear coefficient in the Parseval
estimate and the overlapping parts at indices five and six. For the
linear threshold I checked the transport of the Laurent term, both
third differences and the averaging of the ordered merge weights.
The multiplier after merging is averaged using the full symmetry
of the other factors. It need not be constant for each ordering.

The [cubic proof](https://github.com/1337isnot1337/solved-conjectures/commit/b5cc8af12d3761b5004d9cfab95915161d23ff1a)
uses the [first-column recursion](https://github.com/1337isnot1337/solved-conjectures/blob/86f2dc9d568143fb8cb2a0231fbe38b17578133e/research/goodman-multivalent/first-column.md)
from the earlier research handoff. I checked the positive moment
weights at index four and the endpoint comparisons at indices six
and seven. The [last page of the 1978 article](https://scispace.com/pdf/goodman-s-conjecture-and-the-coefficients-of-univalent-2er3o2o2dh.pdf#page=4)
explicitly leaves the fourth quadratic coefficient in doubt.

For the [near-diagonal theorem](diagonal.md) I checked both ways
of restoring a deleted factor, the marginal distribution of its
time, the maximum density ratio on the shorter paths and the
multinomial counts after merging two ones. The first gap follows
from the classical inverse coefficient estimate. Searches for
the second and third gaps at all degrees, including Lyzzaik–Styer
determinants, returned no matching prior result. This was a
bounded search.

For the [large-degree argument](large-degrees.md), further searches
using high valence, all indices, asymptotic bounds and equivalent
determinants turned up no prior proof with an absolute degree
threshold and no upper or lower restriction on the gap. The proof
requires the upper and lower expansions, a common range above the
degree, and uniform control of high finite differences. I checked
the sign in the divided difference, both circle normalizations,
the ratio after splitting the radial flow, and the error relative
to the first loss even arbitrarily close to Koebe. The number of
exceptional pairs is not bounded numerically here. Each such pair
still quantifies over univalent functions.

Run from the repository root with Python 3 and assertions enabled.

```sh
python3 -B results/goodman-multivalent/check_quadratic.py
python3 -B results/goodman-multivalent/check_linear.py
python3 -B results/goodman-multivalent/check_deletion.py
python3 -B results/goodman-multivalent/check_degree.py
```

The first script verifies the 15 rational comparisons at indices
5–19. The second verifies the 117 comparisons at 11–127, with
rounded cost at most nine tenths of the available bound. It also
checks the inverse and splitting weights through degree 32. The third tests
36 time densities and 5,120 density ratios at vertices.
The fourth checks the constants for the common range, compares
910 multiplier extractions to triangular inversion and checks
8,990 probability ratios for the split inverse. These
checks do not verify the analytic inequalities. The proofs have
been self-checked. There is no independent review or Lean verification.
