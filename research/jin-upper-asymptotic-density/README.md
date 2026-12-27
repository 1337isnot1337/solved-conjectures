# Upper asymptotic density and a lower asymptotic basis

Renling Jin asks [Question 7.1, author's version, p. 16](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=16) in [*Plünnecke’s theorem for asymptotic densities*, Trans. Amer. Math. Soc. 363 (2011), 5059–5070](https://doi.org/10.1090/S0002-9947-2011-05533-9). Write $`\bar d`$ and $`\underline d`$ for upper and lower asymptotic density on $`\mathbb N=\{0,1,\dots\}`$. For an integer $`h\ge 2`$, suppose $`\underline d(hB)=1`$ with repetitions allowed. Is it true for every $`A\subseteq\mathbb N`$ that

```math
 \bar d(A+B)\ \ge\ \bar d(A)^{1-1/h}\,?
```

Jin also asks for the optimal universal lower bound in the event of a negative answer. The full question remains open here. See [issue #3165](https://github.com/1337isnot1337/solved-conjectures/issues/3165).

## What is known

* [Definition 1.4 and Theorems 1.5–1.9](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=6) distinguish three densities. Theorem 1.9 gives strict growth for upper asymptotic density between zero and one. A positive answer would quantify that growth with the exponent known for lower asymptotic density. The counterexample in Section 3 needs only $`\bar d(2B)=1`$. The same distinction applies to [the 2014 paper, Theorem 5](https://jinr.people.charleston.edu/research/plunnecke2-revised.pdf#page=7).
* The [countable group](https://arxiv.org/abs/1311.5372) and [measure graph](https://arxiv.org/abs/1407.4174) bounds use Banach densities. The freedom to translate the counting intervals matters here. [Bulinski’s problem](https://github.com/1337isnot1337/solved-conjectures/issues/1411) uses a lower limit in two dimensions. [Erdős–Turán](https://github.com/1337isnot1337/solved-conjectures/issues/379) concerns representation counts. [Erdős 35](https://www.erdosproblems.com/35) uses Schnirelmann density. These are different targets.

## Partial results

* [A terminal interval criterion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/jin-upper-asymptotic-density/INTERVALS.md) proves the conjectured exponent for every order if an almost full interval accounts for the upper density along a sequence of prefixes. Its proof passes to a closed set of displacements and uses the widths of its successive components to control where the next one can begin.
* [Equality at order two](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/jin-upper-asymptotic-density/EQUALITY.md) constructs a basis $`2B=\mathbb N`$ attaining the square-root bound for each prescribed $`0\lt\bar d(A)\lt1`$. Each block of summands combines a progression with short intervals. The covers in consecutive blocks fit together without leaving holes.

The interval hypothesis allows $`\underline d(A)=0`$. It rules out general profiles with many separate regions of high density. The equality examples bound the best possible guarantee from above.

## Checks on 27 December 2026

Two separate internal Codex readers checked the arguments. The reader of the interval proof checked passage to the local limit, its exact covering property, the finite-union estimate, multiplicities of the component lengths, and the induction through $`\lceil b\rceil`$. The reader of the equality construction checked the short-interval tiling, the maximum ratios at successive endpoints, the switch between scales and the error from future summands. Neither reader found a gap in the stated results. The second file now spells out that the overshoot costs at most the length of the remaining interval and uses an absolute link. The proofs use no numerical certificates. Both are written proofs.

### Prior work

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/3165) gives the initial source check. I used Jin’s January 2009 manuscript from his [publication list](https://jinr.people.charleston.edu/research/publication.html), SHA-256 `e5b4d4ef33e533ffb525ed77d4cd3b95cef2b94920364d3f94f3a951e0d06a96`. His Sections 3 and 5 and the [later version of the counterexample](https://jinr.people.charleston.edu/research/plunnecke2-revised.pdf#page=7) make it important to distinguish full upper density of the final sums from actual density one. Here all sufficiently long prefixes of the final sums are almost full. In the construction every integer is a final sum.

Searches included forms of “weak basis”, “Schwarz basis”, “essential component”, “upper natural density”, “upper Schnirelmann density”, “Plünnecke”, the title, DOI and statement number. Semantic Scholar returned 18 citing records with duplicates and nine abstracts. [The Ruzsa problem on densities](https://arxiv.org/abs/2609.20206) compares densities of a double sumset when the single set has an asymptotic density. [Leonetti and Tringali](https://arxiv.org/abs/2212.11176) prescribe the density of a sumset for a class of summands. Neither supplies this comparison for arbitrary upper density. The [Schnirelmann variant of Erdős 35](https://github.com/lefttosolve2/open-math-agents/blob/1f7396065144b85423a68e19d70aba3a2991d3a5/proofs/Erdos35.erdos_35.variants.plunnecke.lean) estimates the infimum over prefixes.

I checked [the repository’s venue list](https://github.com/1337isnot1337/solved-conjectures/blob/a7c3123f4feaaf7847b3f0b0bc627e9d80feaba8/docs/prior-art-venues.md) through direct queries, repository indices and targeted web searches. Checks included DataCite, the [Omega](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems) and [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9) records, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/4d6159699a7cdd40c1a007c7d612ed5ddd164847/Mathlib), formal-conjectures, Open Math Agents, Palomar, Hexagon, Justin Sun submissions, manuscript and theorem registries, personal repositories, recent preprints and forums. The catalogue check used [main](https://github.com/1337isnot1337/solved-conjectures/tree/a7c3123f4feaaf7847b3f0b0bc627e9d80feaba8) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/63d751f6a087e7c38f5a22408b35152785056f22), open and closed issues and pull requests. The AMS PDF was inaccessible directly, OpenAlex rate-limited the citing list, some combined DataCite queries timed out and direct Conjectures.io access timed out. No prior resolution emerged in this bounded search.
