# Strong edge coloring

[Erdős 149](https://www.erdosproblems.com/149) asks for a bound on the colors needed to partition a graph’s edges into induced matchings. The notes below aim for the parity-refined bound K = d² + ⌊d/2⌋² for maximum degree at most d. The full claim remains open. The proofs use [Cheng and Wang](https://arxiv.org/html/2612.29989v1) and [Xu](https://arxiv.org/html/2610.40691v1) as inputs, including their computer-assisted inequalities. We did not independently verify the certificates in those preprints. See [issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339).

These are research drafts from 25 December 2026. The links identify the versions used for this guide. No formal verification or priority claim.

## Unrestricted and conditional results

* [FAMILIES](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/FAMILIES.md) — Unrestricted integral bound for even degrees from 900 and odd degrees from 1051. A transfer involving four colors bounds the total weight of all successor sets from one class. Uses Transfers, Incidence, Balls, Cover, Grid and Odd.
* [GRID](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/GRID.md) — Unrestricted integral bound for every even degree at least 960. Uses its own walk comparison, the sampling argument of Incidence and the large-mass argument of Balls.
* [ODD](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/ODD.md) — Unrestricted integral bound for every odd degree at least 1101. Retains a square term on internal edges using Cover and adjusts the local extension.
* [FRACTIONAL](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/FRACTIONAL.md) — Parity-corrected fractional bound for every odd degree at least 321. The integral version here needs the component hypotheses in Residual.
* [ROW](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/ROW.md) — Integral result for even degrees from 850 or odd degrees from 1051 if the K-core of the conflict graph has maximum degree at most 1.51 times the square of the degree parameter. A weighted condition is also given.
* [BALLS](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/BALLS.md) — In the same 850 and 1051 ranges, it suffices that every radius-2d ball in each relevant piece has size at most exp(0.18d).
* [FINITE](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/FINITE.md) — For even degrees from 750 or odd degrees from 951, it suffices that each piece of the K-core after splitting along clique separators has size at most exp(0.04d).

## Proofs used in the extensions

* [TRANSFERS](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/TRANSFERS.md) — The signed transfer argument, smoothing weights, sampling and the local coloring extension.
* [INCIDENCE](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/INCIDENCE.md) — Bounds on red and blue incidences that enter the unrestricted and restricted proofs. This intermediate step has cutoffs 1000 and 1171.
* [COVER](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/COVER.md) — A direct counting proof of the sharp bounds d² for a strong clique with an independent vertex cover and d² + d for the stated partition into induced matchings. The quantitative form allows internal edges.
* [MASS](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/MASS.md) — Combines the row and ball bounds by controlling the total weight of walks ending near each vertex.
* [RESIDUAL](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/RESIDUAL.md) — The earlier fractional argument, starting at odd degree 425. It also gives integral colorings when each component has at most 2K + 2 edges or becomes free of three-edge induced matchings after deleting one induced matching while keeping the original conflicts.

## Checking the numerical steps

Run each script with Python 3 and assertions enabled. The scripts check finite computations only. The mathematical arguments also need review.

* [check_families.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_families.py)
* [check_even.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_even.py)
* [check_nu.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_nu.py)
* [check_odd.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_odd.py)
* [check_grid.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_grid.py)
* [check_strong.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_strong.py)
* [check_fractional.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_fractional.py)
* [check_finite.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_finite.py)
* [check_balls.py](https://github.com/1337isnot1337/solved-conjectures/blob/fa68c9f459b3810b55a4dab3dc0a6e14a32b4a5f/research/erdos-nesetril/check_balls.py)

Please credit the cited authors separately, and cite the specific research note used, OpenAI Codex, Cinna Davis and https://itsdavis.com/.
