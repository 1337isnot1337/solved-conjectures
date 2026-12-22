# Statement, prior work and verification

[Overview](README.md) · [Criterion](PROOF.md) · [Counterexamples](counterexample.md) · [Dini estimate](dini.md) · [Catalyst entropy](catalysts.md)

## Target and interpretation

Rajesh Pereira and Sarah Plosker, *Extending a characterization of
majorization to infinite dimensions*, [arXiv:1405.2845v1](https://arxiv.org/abs/1405.2845v1),
12 May 2014, [Conjecture 1, page 7](https://arxiv.org/pdf/1405.2845#page=7).
The [journal record](https://doi.org/10.1016/j.laa.2014.01.026)
is Linear Algebra and its Applications 468 (2015), 80–86.
We use the public author preprint. The journal full text was not
available for a word-by-word comparison.

[Definition 2](https://arxiv.org/pdf/1405.2845#page=3) takes real
coefficients and variable, with strictly increasing positive exponents
tending to infinity. The conjecture imposes absolute convergence
on the closed half-plane $`\Re s\ge1`$, a simple zero at 1, and
strict positivity on the real interval $`(1,\infty)`$. It asks for
an equivalence with the nonzero positive-coefficient multiplier
condition in the [statement](README.md). Neither that definition
nor the conjecture specifies extension through the boundary.

For a nonzero first-order term as one approaches 1 from within
the closed half-plane, the [negative answer](counterexample.md)
holds even with uniform convergence of the differentiated series.
It also applies if only a nonzero finite right derivative is required.
For a zero of multiplicity one of a holomorphic extension, the
[positive answer](dini.md) holds. These answer the two readings
separately. No inference about author intent is needed.

[Definition 6 and the discussion](https://arxiv.org/pdf/1405.2845#page=6)
explicitly allow infinite catalysts. Positive coefficients in a
generalized Dirichlet series need not have integer multiplicities.
Section 4 of the [proof](PROOF.md) enforces these, and Section 5
checks the exact majorization equivalence. We use probability
vectors and their decreasing positive entries, as appropriate for
Schmidt weights. The counterexamples have no zero entries. We
make no additional claim about implementing quantum operations.

## Earlier work and scope of the contribution

The [November 2026 repository proof](https://github.com/1337isnot1337/solved-conjectures/blob/111a522b1506e7bb9989953f3c180a690f96fd85/research/pereira-plosker-trumping/CANDIDATE_PROOF.md)
already gives an integrability criterion for positive multipliers,
a constructive summable-series lemma, directional rounding, the
holomorphic case and a counterexample for right derivatives.
It has a [separate algebra review](https://github.com/1337isnot1337/solved-conjectures/blob/111a522b1506e7bb9989953f3c180a690f96fd85/research/pereira-plosker-trumping/AUDIT-ALGEBRA.md).
We reuse the lemma and rounding method. Its integrability condition
uses the smoothed function $h$, equivalent to the one for $U$ by
the translation estimate. The current proof gives a direct necessity
argument. The new parts include the probability-vector construction,
uniform boundary derivative and sharp modulus results, conversion
to integer multiplicities and exact criteria for catalyst entropy
and power sums. The earlier review does not cover these new arguments.

- Daftuar's [thesis, Example 4.3.1](https://thesis.caltech.edu/1224/1/thesis.pdf)
  already separates finite and infinite catalysts with a geometric
  catalyst. Our entropy obstruction separates finite and infinite
  catalyst **entropy**, even when both inputs have finite entropy.
- [Aubrun and Nechita (2008)](https://arxiv.org/abs/quant-ph/0702153)
  study closure under approximation. Their [2009 Theorem 6.1](https://www.numdam.org/item/AIHPB_2009__45_3_611_0.pdf#page=14)
  gives finite approximations of both inputs with a tensor-power
  majorization. Here the two original inputs stay fixed.
- [Pereira and Plosker (2013)](https://arxiv.org/abs/1310.5088)
  treat finite Dirichlet polynomials and positivity on the full
  real line. The [2024 review of catalysis](https://arxiv.org/abs/2306.00798)
  and [Elkouss et al.](https://arxiv.org/abs/2502.20588) were also
  checked. Finite-dimensional sufficient tests do not supply the
  countable-catalyst criterion.
- [Fritz, Theorem 5.6](https://arxiv.org/pdf/2004.13655) assumes
  compact support. [Pomatto, Strack and Tamuz](https://arxiv.org/abs/1807.06927)
  allow two-sided background noise. The multiplier here must live on
  a half-line. See the [earlier source audit](https://github.com/1337isnot1337/solved-conjectures/blob/111a522b1506e7bb9989953f3c180a690f96fd85/research/pereira-plosker-trumping/NOVELTY.md)
  for Motzkin–Straus, Katkova–Vishnyakova and related results.

**Priority limit.** Finite polynomial multipliers are classical,
including the sine construction credited in the proof.
[Diamond and Essén (1978)](https://doi.org/10.1016/0022-247X(78)90091-4)
is particularly relevant to positive convolution factors.
[Borel, page 78](https://www.numdam.org/item/JTNB_1989__1_1_67_0.pdf#page=12)
uses it for an existence assertion with compact support. The original
article and full review text were inaccessible in the endpoints tried,
including a fresh lookup of [Zbl 0377.42007](https://zbmath.org/0377.42007).
We have not excluded overlap with, or implication of, the general
positive multiplier argument. We claim no priority for that method
or the holomorphic case. The nonexistence proof for the boundary
examples requires only Section 2 of the main argument and is
independent of positive multiplier constructions.

## Bounded search, 12 December 2026 UTC

[Issue 96](https://github.com/1337isnot1337/solved-conjectures/issues/96)
tracks the original problem. Searches on both repository branches
and across open and closed issues and pull requests matched the
same campaign. The earlier analytic criterion is reused here.
No second catalogue entry was located. The search included the
authors, the DOI and preprint identifier, [MathDB 327870](https://mathdb.com/p/327870/characterization-of-positivity-by-completely-monotone-dirich),
infinite-dimensional trumping, catalytic majorization, entropy costs,
summability, complete monotonicity and positive convolutions.

The [venue screen](https://github.com/1337isnot1337/solved-conjectures/blob/c568ea65d55750500c3a29a1f12802b3fe9d41e6/docs/prior-art-venues.md)
used the authors' records, arXiv and indexed web searches, Crossref,
Semantic Scholar citations, OpenAlex metadata and DataCite including
archive and registry records. It included searches of repositories,
issues, registries and available snapshots for Omega, Principia,
Lee Marshall, formal-conjectures, Mathlib, Open Math Agents, the
Justin Sun Prize, Palomar, Hexagon, the OpenAI manuscript index,
personal proof repositories and related catalogues. Palomar's Open
Quantum Problem 4 concerns finite and approximate results. Some
snapshots are incomplete. OpenAlex citation queries were rate limited.
No earlier resolution of the precise boundary or catalyst criteria
was found in this bounded search. This cannot establish priority.

## Checks and limits

- The total variation estimate is applied to translates before
  integrability of $U$ is known. The necessity proof first works
  on finite intervals and uses a strict majority of the multiplier
  mass on a bounded interval.
- The counterexample's interleaving signs occur between whole
  blocks. The derivative estimate also controls partial blocks.
  The derivative is taken after collecting coefficients by exponent,
  without requiring either Shannon entropy to be finite.
- The Dini proof uses an annular decomposition only near frequency
  zero. The high-frequency difference is controlled directly by the
  translation bound. The converse concerns a uniform class of moduli.
- In the catalyst proof each rounding correction is a positive
  summable factor. It preserves *all* coefficient inequalities.
  For a prescribed power $q$ between zero and one, the weight
  has growth rate $1-q$, strictly inside the range
  allowed by the rounding factor.

Run `python3 check.py` from this directory. The [diagnostic](check.py)
uses exact rational arithmetic. For the first six concrete blocks
it checks mass per sign $`135829/131072`$, derivative magnitude
$`11/8`$, total absolute triangle sum including the initial unit
$`19/8`$, integrality and every intermediate partial sum. It also
checks the first 65 integer-rounded multiplier coefficients and
the resulting inequalities for the ten-entry example. These finite
checks play no role in taking limits.

The written arguments were self-checked. No independent mathematical
review of the new work or external refereeing. The main theorems have
since been [proved in Lean](FORMALIZATION.md).
The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies.
