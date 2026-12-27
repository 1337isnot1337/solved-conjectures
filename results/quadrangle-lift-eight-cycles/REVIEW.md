# Review record for eight-cycles in generalized quadrangle lifts

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/README.md) was read in parts by AI sessions other than its author, inside the project. No reader reported a gap in the scope listed. There has been no outside refereeing and there is no Lean proof. The first proof was written for the [research notes](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-572-even-cycles), and [its source page](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/SOURCES.md) records the readings made there. The pages here are a shorter route built from those notes.

## Readings

| Pages | What was checked | Read at |
| --- | --- | --- |
| [MOMENTS](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/MOMENTS.md), [SEVEN](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/SEVEN.md) | Three sessions, for the field sums and low degrees, the leading coefficient and digit choices, and characteristic seven | Research text, unchanged here apart from links |
| [PATHS](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PATHS.md) | The whole page, given the two-moment lemma. The later change adds the words "in the first three coordinates" in Section 1, as that reader asked. | `f5493b4f` |
| [CASES](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/CASES.md) | Two sessions, the whole page in its research form | `489f9733` |
| [COVERED](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/COVERED.md), [REVERSE](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/REVERSE.md), [ALIGNED](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ALIGNED.md) | The calculations, in their research form | `7a05ad6b`, `7eebd16e`, `3cf779ac` |
| [PARAMETERS](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/PARAMETERS.md) | One session for Sections 1 and 2. Two sessions for Sections 3 and 4, each with its own code for the polynomials, the resultants and their greatest common divisor. | `14c1bbb8` |
| How the pages for $`p\ge5`$ join | One session on the research pages with PATHS, and one on the pages here | `4a5c0caf` for README, `3fcbe21b` for CASES |
| [ternary/START](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/START.md), [ternary/CUBIC](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/CUBIC.md) | All of START, Sections 1 and 2 of PATHS for $`p=3`$, and the statement and first section of CUBIC. The rest of CUBIC was read in its research form. | `f4123b20`, `7a4be321` |
| [ternary/TWO](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/TWO.md), [ternary/ALL](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/ternary/ALL.md) | The new first sections and every step that had used a zero digit of $`N`$ or a bound on the number of twos. The moment calculations were read in their research form. | `ca31c4e0`, `a7e673ef` |

The last column gives the first eight digits of the SHA-256 of the text each reader had. Afterwards only formula typesetting and link names changed in the proof pages. The last reader also corrected the link to Problem 11 and asked for the words "in the first three coordinates" on the landing page.

## Calculations

The proof relies on one computer calculation, [`parameters_check.py`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quadrangle-lift-eight-cycles/parameters_check.py). It uses exact integers. Two readers repeated it with their own programs and found the same greatest common divisor.

The remaining scripts would expose an error in an intermediate formula, at small orders only. On 27 December 2026 they gave the following.

- `leading_pairs_check.py` left no pair $`N,D`$ for $`q=5^2,7^2,11^2,13^2,17^2,19^2,23^2,5^3,7^3`$.
- `cases_check.py` agreed with the five cases in 1,431, 38 and 104 comparisons, for Sections 1, 2 and 3.
- `local_check.py` agreed with the polynomials of PARAMETERS in 3,191 comparisons.
- `ternary/start_check.py` passed at orders 9, 27 and 81.
- `ternary/choices_check.py` excluded each of the 10, 96, 712 and 4,800 pairs at orders 27, 81, 243 and 729 by a choice the proof names.

## Prior work

The search on 27 December 2026 covered arXiv, DataCite, Zenodo, OpenAlex, GitHub, the preprint servers and theorem databases in the project's [list of venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), and two general web searches. It found no proof for a proper odd extension field beyond this project's own notes. [Hughes' record](https://doi.org/10.5281/zenodo.25618738) was read in its version of 25 December 2026. A result under a different name could have been missed.
