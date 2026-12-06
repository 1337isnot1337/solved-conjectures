# Modular positivity and the remaining period estimate

Primary-source follow-up to the proposed Viazovska and Sarnak routes,
November 30, 2026. This is a source comparison and research direction,
not a period theorem or a resolution of Lehmer's conjecture.

## The precise flat-torus result

Cohn, Kumar, Miller, Radchenko and Viazovska,
[*Universal optimality of the E8 and Leech lattices and interpolation formulas*,
arXiv:1902.05438v3](https://arxiv.org/pdf/1902.05438v3),
Theorem 1.4 and Corollary 1.5, printed page 8, give universal optimality
in dimensions eight and twenty-four. The corollary includes minima of
theta functions and heights of flat tori of fixed volume. The paper's
Proposition 1.6, printed pages 9–10, is dimension-independent: a Schwartz
minorant with nonnegative Fourier transform bounds the energy from below.
Its periodic proof retains a nonnegative squared Fourier sum after Poisson
summation. The sharp interpolation construction is specific to the stated
dimensions.

The applicable idea here is to design the auxiliary function together with
its Fourier-sign conditions. Our [positive auxiliary contraction](positive-auxiliary-theta-contraction.md)
already gives a positive Poisson expansion for the norm of the full finite
theta vector. That expansion provides a uniform lower bound for the
denominator used in contraction. We must retain the full vector and its
actual integral-lattice hypotheses. A scalar modular theta series cannot
be substituted merely because it comes from an optimal lattice.

A further research question is whether a different Fourier-positive
auxiliary kernel can control the restricted geometric observable while
preserving the relative norm-one unit contribution. No such kernel is
constructed in this note. The cited energy minimum itself is not an upper
bound for the unit count along a geodesic in growing degree.

## The period route suggested by Sarnak

Sarnak's [*Restriction Theorems and Appendix 1 & 2*, June 2008 letter to
Reznikov](https://publications.ias.edu/sites/default/files/SarnakJun08LtrNEW.pdf),
Appendix 2, printed pages 5–8, describes restriction norms through
Plancherel and weighted sums of automorphic periods, with period formulas
relating them to completed L-functions. The archimedean weights determine
which parameter ranges need estimates. The discussion explicitly fixes
the arithmetic level. Its nonsplit torus example, page 6, concerns a
closed geodesic and Waldspurger's formula. Several proposed estimates in
the letter are conditional or prospective; they are not treated here as
proved uniform bounds.

For this campaign the concrete comparison must include the changing
number field, degree, finite source level and normalization of the
primitive relative-unit orbit. A fixed-level estimate in the spectral
parameter does not supply these dependences. The next useful calculation
is therefore the period or restriction formula for the particular theta
source, with its local factors and orbit normalization retained, rather
than a generic invocation of mixing.

The current source construction controls an ambient geometric norm.
Its restriction to the smaller arithmetic quotient and then to the
relative-unit orbit is the remaining analytic task. Subtracting the
ambient geometric mean does not automatically subtract the mean after
restriction. These distinctions persist even when the modular source is
holomorphic and cuspidal.

## A proved follow-up to the Sarnak suggestion

Dana Abou Ali, [*On the L2-restriction norm problem for closed geodesics
on the modular surface*, arXiv:2211.04983v1](https://arxiv.org/pdf/2211.04983v1),
Theorem A, printed page 2, proves a restriction-norm bound
$`\ll_{D,\epsilon}t^{7/64+\epsilon}`$ for a normalized Hecke--Maass
cusp form on the modular surface and the closed-geodesic packet of a
fixed positive fundamental discriminant $`D`$. The implied constant
depends on $`D`$.

Theorem 5 and equations (9)--(11), printed pages 9--10, express the
squared restriction norm through positive toric-period terms, retaining
the reciprocal total packet length. Lemma 3.1, page 10, gives the
archimedean weight at frequency $`r=\pi n/\log\epsilon_D`$, with
exponential decay beyond the spectral range. This directly implements
the cited Sarnak suggestion.

For this campaign, the useful template is the positive period sum with
its actual packet-length and local factors retained. The theorem does
not provide a constant uniform in our trace-field degree, discriminant
or marked level; nor is our restricted theta function automatically a
single Hecke--Maass eigenform on that surface. A transfer must establish
those properties or work with the full spectral decomposition.

## Arithmetic variance and what the averaging supplies

Luo, Rudnick and Sarnak,
[*The variance of arithmetic measures associated to closed geodesics on the modular surface*, October 17, 2008 author version](https://web.math.princeton.edu/sarnak/LRSoct16.pdf),
Theorems 1.1–1.2, printed pages 6–7, establish an arithmetic variance
by averaging discriminant-packet periods on the fixed modular surface.
The variance and the symmetrized dynamical correlation form are
simultaneously diagonal in the joint automorphic decomposition; their
ratio on each constituent is an explicit constant times its central
$`L`$-value. Sections 6 and 7.2, printed pages 36–40, obtain this through
theta-lift Fourier coefficients, exact lift norms and Rankin–Selberg
mean squares.

This supplies a precise way to remove cross terms **after averaging
over discriminants**. It does not diagonalize our single-packet
[coherent toric matrix](coherent-toric-vector-reduction.md). Transferring
the method requires a quantitative estimate for that matrix, with the
varying trace field and actual marked level retained. No such transfer
or uniform remainder estimate is proved here.

A recent related result is Constantinescu–Nordentoft,
[*Non-vanishing of Geodesic Periods of Automorphic Forms*, GAFA 35 (2025)](https://link.springer.com/article/10.1007/s00039-025-00715-z).
Theorem 1.3 bounds the vanishing set for a fixed level-one Hecke–Maass
form as primitive geodesic length grows. Theorem 1.5 gives typical
square-root-length size under its stated hypotheses, which include a
cusp in the general Fuchsian case. These are distributional statements
for a fixed form and surface. They do not apply directly to our compact
Salem curve, to every short orbit, or to a field-varying theta source.

## Arithmetic collars and thin-part volume

Frączyk–Hurtado–Raimbault,
[*Topological complexity of arithmetic locally symmetric spaces*,
arXiv:2202.13619v2, 2 February 2026](https://arxiv.org/pdf/2202.13619v2),
Theorem C, printed p. 3, makes the arithmetic Margulis threshold
proportional to the degree of the adjoint trace field. Theorem D,
printed p. 4, gives constants depending only on the fixed symmetric
space such that

```math
\mathrm{vol}(M_{\le\eta_X[k:\mathbb Q]})
 \le\mathrm{vol}(M)e^{-c_X[k:\mathbb Q]}
```

for irreducible arithmetic quotients. These statements include orbifolds.
The revised paper separates the broader convergence argument into
[*Benjamini–Schramm convergence of arithmetic locally symmetric spaces*,
arXiv:2602.01784v1](https://arxiv.org/pdf/2602.01784v1), whose Theorem A
fixes a noncompact semisimple group and takes pairwise non-conjugate
congruence arithmetic lattices.

This suggests a further route on the [Salem ternary surface](primitive-ternary-period.md),
where the noncompact symmetric space has fixed dimension, after matching
the actual adjoint trace field and quotient. The varying-dimensional
orthogonal model does not inherit uniform constants from these statements.
Thin-part volume is measured against ambient volume; it does not bound
the [specified unit-orbit average](relative-unit-logarithms.md#exact-kernel-and-unfolding).
A quantitative comparison between that orbit and ambient measure remains
necessary. No such comparison is inferred here.

## Audit scope

The coordinator read the actual theorem, corollary and periodic
linear-programming proof in version 3 of the first paper, and the actual
restriction/period discussion in Sarnak's letter. This records the
applicable statements, not a claim that either source resolves the
varying-field period estimate. No numerical or formal verification is
claimed.
The coordinator also read Abou Ali's actual Theorem A, Theorem 5,
equations (9)--(11) and Lemma 3.1 at the version and pages above.
The coordinator read the actual Luo–Rudnick–Sarnak statements,
normalizations and theta-lift formulas at the specified pages, and
Constantinescu–Nordentoft's actual Theorems 1.3 and 1.5. These are
statement-and-scope checks; no new audit of their full proofs is claimed.
The coordinator and independent three-flow reviewer read the actual
Frączyk–Hurtado–Raimbault Theorems C and D in version 2, their orbifold
scope, and Theorem A in the separate 2026 convergence paper. Both passed
the added source attribution and scope, including the fixed-group and
distinct-lattice qualifiers. This is a statement-and-scope check.
