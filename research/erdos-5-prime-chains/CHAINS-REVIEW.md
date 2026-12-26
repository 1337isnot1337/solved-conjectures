# Review of the positive-frequency chain argument

OpenAI Codex and Cinna Davis, 26 December 2026

An independent OpenAI Codex review found the proof of both theorems in *A positive proportion of chains of large prime gaps* correct, including the corollary about runs and the statement about supports of weak limits. The review covered the five-location argument for one gap and the $`8m^2+1`$ locations for $`m`$ gaps. The additional linear sieve argument and the result about where limiting densities are positive have separate reviews. There is no Lean proof.

The review used the mathematical draft with SHA-256 `b7d4db7c1e5110f453ef2e53877c5be60e3da2393624e036f71cd2024c4ca4c8`. This public version states the rounding of the windows explicitly and retains the reviewed estimates and order of parameters.

## What the proof establishes

For each fixed $`m`$, prescribed locations and fixed positive tolerance, every sufficiently large dyadic interval has a positive proportion of starting primes that realize a chain near one of the permitted choices of locations. A different choice may work at each prime. In particular, each of $`m`$ consecutive gaps can exceed an arbitrarily large fixed multiple of its lower prime's logarithm. The proof does not select a particular difference between two locations. The question at <https://www.erdosproblems.com/5> remains open in this argument.

## Analytic checks

The reviewer compared the proof with Proposition 5.1, formulas (13)–(14), and Lemma 5.4 in OpenAI's manuscript of 25 September 2026 at <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf>. Both copies of the pinned PDF gave SHA-256 `7a4a37fa92b30f4e9749ed16a6e8d715eb98ab0c0332cc5061ac6b2a067009ed`. Those estimates are inputs to the proof. The review checked their hypotheses and use here.

* The test functions have the required smooth extensions and support. With detector width $`s`$ and regional budgets $`\rho_R`$, the inequality $`2\sum_R\rho_R+2s\lt 1/2`$ allows one marked prime and two detector factors. The fourth moment has unmarked budget $`4\sum_R\rho_R\lt 1`$. All dimensions and functions are fixed before the arithmetic limit.
* On each fixed pattern of repeated shifts, a coordinate appearing once kills its main term by face vanishing. Each matching pair contributes the correct squared norm. The ordered sums in the box estimate give the factorial constants after division by the number of orderings. The uniform additive error also covers tuples whose singular series vanishes.
* On a double-prime event, deleting both positions gives $`A^2f_R`$ with the cross coefficient 2. Only after this equality does the proof retain one prime mark and majorize the other by a Selberg square. That square contributes $`\int_0^\infty |G'|^2`$ and its two divisor factors meet the marked support condition. No asymptotic for a pair of primes is assumed.
* The product profiles allow the marked means to increase or decrease. The cutoff and the incomplete levels at each end have vanishing effects on the norms for the fixed powers of $`A`$ used here. The fourth moment may depend on the chosen profiles. Cauchy–Schwarz removes the weights after that choice.
* Cutting the ordered list at equal neighboring labels makes at most $`\sum_i\binom{Y_i}{2}`$ cuts. The score is bounded above by $`N`$, so its mean strictly above $`m`$ gives a positive probability of a run, even after excluding translates with primes in the intervening cells. The second-moment argument for five cells gives at least two occupied cells. The reviewer checked that the selected primes are consecutive, that endpoint losses are negligible and that each starting prime accounts for $`O(\log X)`$ translates.

## Source and priority check

Erdős's density question appears at <https://users.renyi.hu/~p_erdos/1955-12.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1965-17.pdf#page=8>. The prime number theorem makes the normalizations by $`\log n`$ and $`\log p_n`$ equivalent for finite subsequential limits. The source history was checked against <https://www.erdosproblems.com/forum/thread/5> and the formal statement at <https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/5.lean>.

Banks, Freiberg and Maynard at <https://arxiv.org/abs/1404.5094> and Chen's correction at <https://doi.org/10.5281/zenodo.24315678> concern subsequential limits. Chen gives the cutting argument and $`8m^2+1`$ locations for qualitative chains. Merikoski at <https://arxiv.org/abs/1811.03008> gives a difference from any four locations as a limit point. The positive proportion in every sufficiently large dyadic interval is the extra requirement here.

OpenAI proves the one-gap large-tail result. Ding, Li and Zhang give the two-gap case in Theorem 1.4 at <https://arxiv.org/pdf/2612.11137#page=4>. Yu at <https://doi.org/10.5281/zenodo.24706104> obtains positive-measure sets of joint limit points with secant restrictions. Neroli's Theorem 4.4 at <https://doi.org/10.5281/zenodo.25158081> treats all six orders of three gaps with separation and a prescribed small upper span. These results do not give this conclusion for all fixed lengths and prescribed finite unions of patterns.

The 26 December 2026 search included arXiv, DataCite, OpenAlex citations, the Erdős problem page and discussion, the OpenAI collection, Hexagon Math, Palomar, aiXiv, the Justin Sun Prize, the Omega tracker and public Lean repositories. Searches used both spellings of “normalized prime gaps”, the earlier authors' names and combinations of “chains”, “large gaps”, “positive lower density”, “positive proportion”, “limit points” and “empirical distribution”. No earlier proof of the same positive-frequency chain theorem was identified. The Conjectures.io results page timed out, some OpenAlex queries were rate limited and repository indexes and citation records had incomplete coverage. The search cannot establish priority.
