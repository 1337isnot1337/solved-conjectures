# Scope and self-review

## Source match

The [generic question, arXiv:math/0203240v3](https://arxiv.org/abs/math/0203240v3)
is posed immediately after Hypothesis 1 by Kostrykin, Makarov and
Motovilov for bounded self-adjoint operators. It asks whether
$`\|V\|<d/2`$ suffices for strict contraction. In
[Seelmann's account](https://arxiv.org/abs/1310.4360), problem (i)
asks for the optimal universal threshold for possibly unbounded
self-adjoint operators. The [journal article](https://doi.org/10.1007/s11854-018-0042-y)
gives a sufficient constant of $`0.4548399\ldots`$.
[SP-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/6e446df3aa663472b2987a48a35a25468edd9c3b/eigenvalues-and-inverse-problems/SP-01/README.md)
also records a rank-two result and a Hilbert–Schmidt condition.
Our result on the best threshold does not determine the best
angle function in Seelmann's separate problem (ii).

The [Kostrykin–Makarov–Motovilov paper, arXiv:math/0306025v2](https://arxiv.org/abs/math/0306025v2),
introduction, asks question (ii) and conjectures that in Case I
$`\|V\|<\sqrt3\,d/2`$ already gives a strict contraction of the
difference of the spectral projections. It appeared in
[Transactions of the AMS 359 (2007), 77–89](https://doi.org/10.1090/S0002-9947-06-03930-4).
The spectral inclusion itself and sharpness of the separation threshold
are prior results.

[Seelmann, arXiv:1412.6294v2](https://arxiv.org/abs/1412.6294v2),
equations (1.1)–(1.4), makes explicit both the possibly unbounded
operator setting and the conjectured value of the best off-diagonal
constant. His Theorem 2.5 gives a sufficient constant above
$`0.6940725`$. See also the [journal version](https://doi.org/10.1090/proc/13118).
The present argument treats arbitrary separated spectral sets even
when neither is contained in a gap of the other.

The [2021 paper](https://files.ele-math.com/articles/oam-15-74.pdf)
unifies results on indefinite and semidefinite perturbations.
[Baranov and Motovilov, December 2026](https://arxiv.org/abs/2612.03563)
study estimates for symmetric norms in the finite-gap setting.
[SP-02, 28 November 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/6e446df3aa663472b2987a48a35a25468edd9c3b/eigenvalues-and-inverse-problems/SP-02/README.md)
gives the sharp threshold for a rank-one coupling. The proof
here neither assumes compactness nor imposes a rank bound.

## What the argument uses

1. Spectral inclusion holds along the whole path of perturbations.
   In the real-part test, the same-side diagonal blocks are bounded
   away from zero. Perturbation terms between the upper and lower
   sides have opposite signs and cancel in the real part.
2. Each original interval is the hull of just the selected spectrum
   between successive pieces of the other part. A gap inside the
   selected part with no intervening opposite spectrum can be included
   in that hull. Distinct hulls are separated by at least twice the
   original spectral distance.
3. For general perturbations the full residual norm controls a single
   weight whose value on the opposite spectral part is one. This
   uses the smaller half-gap constant. The scalar inequality is shared,
   while the off-diagonal block identity is used only at the larger
   threshold.
4. In the off-diagonal local lemma, the two conditions are imposed simultaneously
   for a closed and open argument. Neither is assumed at the endpoint.
   The first proof uses approximate norm-attaining vectors for a
   positive operator, so continuous spectrum is allowed. The quadratic
   comparison treats the radius-zero case separately where the
   square-completion coefficient can vanish.
5. Only the restriction of another interval's weight to the current
   output interval is inverted. It is positive there. The bound
   on the sum of the inverses is pointwise on the original spectrum
   and remains valid for any spectral multiplicity.
6. Uniformity is essential. Separate strict inequalities for finitely
   many intervals would not suffice in a limit. The strict perturbation
   assumption permits normalization with $`D>1`$, so the global estimate
   stays strict even when interval widths and counts tend to infinity.
   The approximation changes only the bounded perturbation on the
   full space. The continuous cutoffs identify the intended open-set
   projections on both the truncations and the limiting operator.

## Checks and limitations

[Exact checks](check_identities.py) using SymPy 1.14.0 passed nine
identities, including the factorization in (5) of the local argument.
Rational tests passed 360 reciprocal sums and 3696 individual weight
checks, including singletons and widely varying interval lengths.

[Optional stress tests](stress.py) using NumPy 2.5.5 passed on
1024 off-diagonal perturbations with 4637 selected intervals and
1024 generic perturbations with 4598 intervals. They include
dense, sparse and rank-one couplings, repeated eigenvalues, singleton
intervals and wide intervals, with coupling norm close to the
corresponding normalized threshold. They test both local inequalities and the
combined lower bound. These floating-point checks do not certify
the theorem. No code is a dependency of the proof.

Lean verifies [both theorems and their sharpness](README.md#verification).
There has been no independent mathematical review. The
[owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
was active at preparation.

## Prior work and attribution

The 12 December 2026 search used the authors, primary identifiers,
the off-diagonal and generic constants, projector estimates, maximal
angle and subspace perturbation terminology. It covered the original
and later papers, citation records in Semantic Scholar, DataCite,
arXiv, both project branches, issues and pull requests, formal-library
searches and the repository's prior-work checklist, including Principia,
Omega, Palomar, Hexagon, Valency and AI result catalogues. Common-gap
statements and specialized rank bounds were screened separately.
No earlier resolution was found. The search is bounded. OpenAlex
limited queries and direct access to certain publisher, author and
search pages failed.

Developed by OpenAI Codex for Cinna Davis's research project.
[Tracking issue #1657](https://github.com/1337isnot1337/solved-conjectures/issues/1657)
and [tracking issue #1665](https://github.com/1337isnot1337/solved-conjectures/issues/1665)
record the two claims and evidence.
