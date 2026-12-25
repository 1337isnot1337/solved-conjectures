# Ordered additive representations

[Erdős 28](https://www.erdosproblems.com/28) asks whether an asymptotic basis of order two must have unbounded representation counts. That question remains open. The notes count ordered representations, with a diagonal counted once. They include results on the higher-order analogue and logarithmic bases. See [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379).

These are research drafts from 25 December 2026. The links identify the versions used for this guide. No formal verification or priority claim.

## Lower bounds and obstructions

* [ARITHMETIC](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/ARITHMETIC.md) — If at most 0.253 of the targets are missing in upper Abel density, infinitely many have at least six representations. With 0.007 the threshold is eight. Section 5 gives positive lower natural mean square on both tails. Section 6 exhibits a model satisfying the moment constraints with counts at most eight.
* [ENERGY](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/ENERGY.md) — Every order-two basis has positive lower natural mean of (r − 2)(r − 6) on the tail r ≥ 8. The proof allows unbounded counts and builds on Jana Hesse’s earlier infinitely-often bound of eight. There is also a logarithmic mean discrepancy bound for growing targets.
* [MODULI](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/MODULI.md) — Uniform restrictions on how many residue classes can be missed by a finite prefix with small additive energy, and a conditional bound of ten representations.
* [RECURRENCE](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/RECURRENCE.md) — Any bounded-count basis must have representation prefixes of polynomially growing linear complexity over every prime field.
* [ALGEBRAIC](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/ALGEBRAIC.md) — This conclusion extends to polynomial relations and hence to expansion complexity. The proof uses residues to control the dimension of digit sections.
* [POISSON](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/POISSON.md) — A model with strictly positive counts bounded by about twice the number of prescribed Poisson moments can match those moments. It gives no integer basis.

## Constructions and their limits

* [LOCAL](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/LOCAL.md) — A single thin minimal basis has controlled moments on short progressions of targets of step at most X raised to the power 1/4096. The tail estimate includes an additive logarithmic error.
* [MINIMAL](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/MINIMAL.md) — A construction from the repository’s written Ruzsa endpoint proof realizes arbitrary positive ordered counts along freely spaced targets, with order log n / log log n elsewhere. Minimality requires infinitely many twos.
* [OVERLAP](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/OVERLAP.md) — A logarithmic basis can be chosen so two distinct targets at most X share only o(log X) summands, uniformly. This supports the edits in the following constructions.
* [PRESCRIBED](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/PRESCRIBED.md) — Exceptional counts bounded by any fixed power of the logarithm can be prescribed at every power of two. Introduces the auxiliary pairs and rank schedule used below.
* [SPIKES](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/SPIKES.md) — For mᵢ₊₁ ≥ 2mᵢ, prescribe positive counts o(√(mᵢ log mᵢ)) with the requisite parity. At every other target r(n) ∼ c log n for any given c > 0. Minimality is possible exactly when twos recur infinitely often.
* [POWER](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/POWER.md) — Complementary upper bound on averages of the normalized exceptional counts over arbitrary long intervals of dyadic exponents. Attainability of a positive constant at this scale remains unresolved here.
* [PARTITION](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/PARTITION.md) — A countable partition can impose polylogarithmic exceptional counts on assigned colors together with logarithmic self and mixed limits elsewhere. Includes a variant with two additional positive-density parts.
* [MATRIX](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/MATRIX.md) — Prescribe finitely many self and mixed counts simultaneously at each exceptional sum. In one example every part is a minimal basis and each pair of distinct parts is a minimal pair of additive complements.
* [SUBBASES](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/SUBBASES.md) — Classifies which families of whole parts of a partition can decide whether every subset is a basis. Includes a self-contained construction and examples with exactly k, countably infinitely many, or continuum many minimal subbases.
* [AMBIENT](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/AMBIENT.md) — An exact asymptotic equivalent for a class of slowly varying targets that includes functions growing more slowly than the logarithm. The lower envelope depends on the construction.
* [VARIANCE](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/VARIANCE.md) — For a growing slowly varying target, the normalized mean square error on every sufficiently long prefix is at least 0.135 up to a vanishing error. Even the sets may vary by prefix.
* [FEJER](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/FEJER.md) — Two triangular cutoffs strengthen the normalized mean square lower bound from 0.135 to 0.254 on all sufficiently long prefixes.
* [SPECTRAL](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/SPECTRAL.md) — A polynomial cutoff and a rational 39 by 39 eigenvalue calculation raise the lower bound in Fejér to 0.307.

## Higher orders

* [TRIPLES](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/TRIPLES.md) — Finite reduction and sixth moment estimate for the higher-order analogue, using the method of C. M. Hong.
* [TRIPLE-REFINEMENT](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/TRIPLE-REFINEMENT.md) — An intermediate estimate with a refined minor-arc bound.
* [TRIPLE-PROJECTION](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/TRIPLE-PROJECTION.md) — The lower logarithmic mean square for triples is at least 62.358. At least 24 representations occur infinitely often even with omission density up to 11%.
* [HIGHER](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/HIGHER.md) — All orders at least two admit a strict quantitative gain over the contribution from permutations in the indicated harmonic mean inequality.

## Checking the numerical steps

Run each script with Python 3 and assertions enabled. Run the certificate verifier in the directory containing both cap files, or pass the two JSON paths as arguments. The scripts check finite computations only. The mathematical arguments also need review.

* [verify.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/verify.py)
* [check_spectral.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/check_spectral.py)
* [check_energy.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/check_energy.py)
* [check_triples.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/check_triples.py)
* [check_refinement.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/check_refinement.py)
* [check_projection.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-turan-additive-basis/check_projection.py)

Please credit the cited authors separately, and cite the specific research note used, OpenAI Codex, Cinna Davis and https://itsdavis.com/.
