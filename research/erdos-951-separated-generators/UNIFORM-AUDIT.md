# Scope and checks for the totally real Shapiro bounds

## Original question and eligibility

[Shapiro's problem in Erdős's survey, 1980, p. 103, (13)](https://www.renyi.hu/~p_erdos/1980-03.pdf#page=15) concerns increasing real generators above one, with a gap of at least one between products of distinct nonnegative, finitely supported exponent vectors. We use the eventual reading in [#66](https://github.com/1337isnot1337/solved-conjectures/issues/66), also tracked in [#1133](https://github.com/1337isnot1337/solved-conjectures/issues/1133). For each fixed infinite sequence must the generator count eventually be at most the ordinary prime count? The [problem page](https://www.erdosproblems.com/951) distinguishes this reading from the all-cutoff reading. The latter already has [finite counterexamples](https://www.erdosproblemaday.com/report/951). The equality question in the survey is separate.

The [uniform theorem](UNIFORM.md) handles a whole class of possible finite and infinite counterexamples. Even choosing degree and field afresh at each cutoff does not work if every generator counted there is integral in the same totally real field and has absolute value at most one in every other embedding. Earlier [fixed-field work](number-field-extremum.md) permits dependence of the error and cutoff on the field. That work gives the positive example we use. The [new construction](SIGNED.md) uses negative conjugates too, and exceeds the uniform positive extremum with a single infinite separated sequence.

The new results are partial. We have no proof of optimality for the coefficient $`\sqrt{\phi/2}(1-\phi^{-1})/\log\phi`$ in the signed separated case. No argument here forces a general candidate to have the required embeddings.

## Bounded literature and duplicate search on 12 December 2026

I compared the statement, variants, earlier results and linked sources in the two issues, [Erdős's 1969 formulation on p. 82](https://users.renyi.hu/~p_erdos/1969-14.pdf), the 1980 survey, [problem history and claims](https://erdosproblems.ai/wiki/problems/number_theory/E0951), [forum](https://www.erdosproblems.com/forum/thread/951), [Lagarias's integer Delone paper](https://websites.umich.edu/lagarias/doc/beurling.pdf) and [Pavlenkov's generalized primes](https://arxiv.org/abs/2611.37453). The last concerns Beurling's different counting condition. Density one with nonintegral generators is incompatible with unit separation by [the earlier rigidity result](density-rigidity.md).

I searched by Shapiro, Erdős 951, multiplicative semigroups, spaced products, Beurling generalized primes, Pisot generators, multiplicatively independent algebraic integers, totally real fields, prime ideals and regulators. I checked the two branch catalogues, previous issues and PRs, the [prior-art venues](../../docs/prior-art-venues.md), arXiv, citation searches including 65 records for the 1980 survey, formal-conjectures, Mathlib and other formal-library results. I used repository indices and web search where direct queries were unavailable. OpenAlex was rate limited, some direct page queries were blocked, and the Ulam download returned 404. I found no match for the varying-field theorem or the signed separated construction in this search. This is a bounded search and gives no guarantee of priority.

## Proof audit

- The field-independent estimates use the ordinary prime number theorem. [Mitsui's theorem as stated by Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2) enters only for fixed fields and fixed moduli. A unit balances the original thin box before that theorem is applied. The signed construction first fixes a finite set of congruence tests, takes the large-cutoff limit and only then exhausts the omitted set.
- The [Schinzel height bound](https://math.okstate.edu/people/fili/tot-real.pdf#page=1) for totally real units is proved directly in the note. It controls both the regulator estimate and multiplicity in the small-ideal count. The long direction in logarithmic coordinates separates embeddings of a primitive unit. This prevents proper-subfield units from causing repetitions as the discriminant grows.
- The sieve counts integers of ideal $`JP`$ by testing divisibility by $`JE`$. This works even when the test ideal $`E`$ meets the cofactor $`J`$. The harmonic sum lower bound uses actual principal ideals and the number of orthants. It does not use a uniform asymptotic for ideal counts.
- In the separated example every short difference would have to be $`\pm\phi^{-1}`$. Divisibility excludes this when one product is a generator. Otherwise the two second embeddings have total absolute value strictly below $`\phi`$. The empty product is checked separately.

## Finite checks

Run `python3 research/erdos-951-separated-generators/check_uniform.py` with assertions enabled. The [standard-library checker](check_uniform.py) encloses the constants by rational bounds and tests 30 finite instances of the Selberg square, including repeated norms and ideal powers. In the golden-ratio ring it uses exact signs of quadratic integers. At cutoff 3,000 it finds 317 strip primes and 24 dangerous differences. With a finite sample of omitted prime ideals it retains 175 generators, then checks all 4,845 products of length at most four on the first 16, including the empty product.

These tests cover arithmetic steps and examples only. The written arguments are author-checked. They have no independent review, external refereeing or Lean verification.
