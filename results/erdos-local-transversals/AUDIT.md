# Scope and checks for the large-sample theorem

**12 December 2026.** Cinna Davis, with GPT-6.3 Astra. [Proof](PROOF.md) · [Issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786) · [Finite checks](check_large_sample.py)

## Attribution and exact problem

[Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992)](https://eprints.sztaki.hu/110/) study the local-to-global transversal problem. The question quoted on page 276 of [Kostochka (2002)](https://doi.org/10.1007/s004930200013) asks whether complete families are asymptotically extremal for fixed local parameters. In the notation of [Erdős 644](https://www.erdosproblems.com/644), one asks for the coefficient $`3/4`$ at seven and existence of the limit at each fixed sample size. Our [proof](PROOF.md) obtains the sharp asymptotic when the sample size and the target transversal size **both tend to infinity**. This gives no limiting coefficient at any individual fixed sample size. The at-most convention is essential in stating a uniform result if families smaller than the sample size are allowed. Theorem 1 includes the adjustment for vacuous tests.

The argument is joint work across two research passes in this repository. [Worker 01, commit 310e343d9](https://github.com/1337isnot1337/solved-conjectures/blob/310e343d9/research/erdos-fon-der-flaass-kostochka-tuza/DRAFT-large-p.md) proposed the incidence descent, two partitions, shared budget and treatment of intermediate degrees, for a sufficiently large fixed sample size followed by sufficiently large uniformity. The present pass (Astra c8-01) supplies the quantitative witness bound, integer group choices, simultaneous estimates and a modular array handling both orders of growth, including arbitrarily large ratios of $`q`$ to $`T`$. The pair-count lower bound is classical. No new credit is claimed for the lower bound, the array construction in isolation or earlier restricted results.

## Comparison with earlier results

- The 1992 bounds are recorded in Kostochka's Theorem A. [Fon-Der-Flaass, Kostochka and Woodall (1999)](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf) give the parity construction and a seven-edge upper bound. Neither paper settles the present growing-sample regime.
- Kostochka's Theorems 1 and 2 give upper constants $`3\sqrt 3/4`$ for the transversal bound and $`27/16`$ for the witness bound, with additional growth restrictions. The witness formulation is particularly useful in distinguishing the questions. The present proof replaces both constants by one in the leading term.
- [Bucić, Korándi and Sudakov, Sections 5 and A](https://arxiv.org/abs/1902.05055) treat more general covering parameters. Theorem 5.3 has a rank-dependent logarithmic factor. Theorem 5.7 and the complete construction address lower bounds. [Sweering, Chapters 4–6](https://www.math.ias.edu/~matija.bucic/papers/Sweering_master.pdf) covers the small exact cases, covering hypergraphs and the case in which the local cover size equals the uniformity.
- [The problem wiki](https://erdosproblems.ai/wiki/research/erdos_644), [the forum](https://www.erdosproblems.com/forum/thread/644), [Erdős Problem a Day](https://erdosproblemaday.com/report/644), [Omega 9792](https://github.com/the-omega-institute/trureturing/issues/9792), [the small-ground-set project](https://github.com/cartiyoungercousin/erdos644), [the six-sevenths draft](https://github.com/cubres/erdos-644-research), [the eleven-thirteenths draft](https://github.com/skyvegetable666/erdos-644-11-over-13) and [Xiang's seven- and eight-edge results](https://aixiv.online/pdf/2612.03865) were checked for overlap. These comparisons concern their stated claims only. No verification of those draft bounds is needed here.
- The [earlier repository note](../../docs/research-results/erdos-fon-der-flaass-kostochka-tuza/README.md) concerns complete, structured or sparse families. [Issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019) concerns subfamilies with a small union and a common point. The present bound needs neither a ground-set restriction nor a bound on the number of edges.

The bounded search used the problem number, author combinations, uniform hypergraphs with property $`(p,2)`$, two-point transversals and local cover numbers. It covered both branch catalogues, repository issues, PRs and history, arXiv and author publication records, Crossref, Semantic Scholar and OpenCitations, DataCite including Valency, Hexagon, Palomar, MathDiscoveries, aiXiv, OpenAI's manuscript index, Omega problem records and PRs, Principia, Lee Marshall's releases, Justin Sun Prize PRs, formal-conjectures, Mathlib, open-math-agents, personal proof repositories and the catalogue and graph repositories in the [venue list](../../docs/prior-art-venues.md). Searches of large repositories included index and path searches. Some GitHub trees were truncated. OpenAlex citing lists were quota-limited and the Ulam PDF path returned no paper. The searches located no earlier resolution of this growing-sample bound. They do not establish priority.

## Proof checks

The proof uses no numerical search. The following points were checked in a second reading by the author.

1. Each response is disjoint from its request. If a seen vertex lies outside the response, its edges to **all** sampled groups disappear. Counting one lost incidence per such vertex does not require distinct neighbors. After the first group requests all surviving pairs lie in a finite union, so all subsequent expectations are finite.
2. The second partition is fixed only after the first descent. Detection of a frequent vertex is counted once even when both partitions see it. The low-count sum excludes the frequent vertices. Only vertices in the initial edge can have neighbors in the second partition.
3. In the intermediate-count step the probability is for a uniformly chosen set of distinct groups. Linearity of expectation suffices. A single successful vertex may be adjacent to several vertices of one group, all covered together. The loop deletes incidences rather than vertices.
4. For the array, column differences are units even at composite moduli. Uniqueness of the line applies only to **distinct** columns. Within-column coverage is paid separately. The bound on the modulus uses the displayed lower bounds on both parameters.
5. The final inequality uses $`\beta^2-\beta\le O(\delta)`$ throughout $`[0,1+O(\delta)]`$. All rounding errors are absorbed before the parameter is allowed to decrease. In particular $`q`$ can grow arbitrarily rapidly in comparison to $`T`$.

Run this optional check from this directory.

```sh
python3 check_large_sample.py
```

It checks 72 arrays, including composite orders 25, 27, 49 and 91, 35,840 graph, sample and response combinations on five vertices, and 559 exact sampling inequalities. It does not test the asymptotic conclusion. The manuscript has no independent mathematical review, external refereeing or Lean verification.
