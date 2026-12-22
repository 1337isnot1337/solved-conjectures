# Sources and verification

## Statement and scope

Mingyang Deng, Jonathan Tidor and Yufei Zhao, [*Uniform sets with few progressions via colourings*](https://doi.org/10.1017/S0305004125000106), Math. Proc. Cambridge Philos. Soc. 179 (2025), 79–103, Definition 3.4 and the paragraph immediately following it. I compared the journal version with [arXiv v2, page 7](https://arxiv.org/pdf/2307.06914v2#page=7). The parameter is defined for subsets of an integer interval. The loss in the exponent may tend to zero. Triviality is tested separately at each value, so identifying the correct weighted sum and its subset sums matters.

The proof settles the sharp exponent at lengths six and ten. It supplies a sufficient condition for an arbitrary ordered linear form to attain the counting exponent on one set. It gives neither a constant-factor lower bound in every arity nor a classification of all forms. The conjecture for all even lengths and the general problem about uniform sets with few progressions are separate open questions.

## Comparison with existing work

- [Melvyn B. Nathanson, *Sidon sets for linear forms*](https://doi.org/10.1016/j.jnt.2021.11.011), Section 7, question (3), asks for the exact largest size for forms with property N, meaning all subset sums of the coefficients differ. The gcd hypothesis implies property N. It is stronger, as $`(1,3,5)`$ shows.
- In [Nathanson’s Sidon systems problem](https://arxiv.org/abs/2104.12711), different variables may use different sets. The [repository’s solution](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/nathanson-sidon-systems) exploits that freedom. Here the same word encoding is used for every input, including repeated inputs.
- [Christian Táfula, *Bounded asymptotic bases for linear forms*](https://arxiv.org/abs/2609.11848), Theorem 1.2 and the injectivity lemma in its proof, use distinct valuations at one prime with a tiling condition. The binary step of our proof uses the same elementary digit separation. Neither of the displayed binomial rows can be separated by valuations at a single prime. For $`(1,5,10)`$ only 2 and 5 occur and each gives a tie. For $`(1,9,36,84,126)`$ the only possibilities are 2, 3 and 7, each with a tie. The new step in (3)–(6) is to recover one input and reuse a separate construction for the entire remaining form, changing primes as necessary. Our finite sets do not furnish a bounded asymptotic basis.
- [Sándor, Yang and Zhou](https://arxiv.org/abs/2111.15485) study perturbations of sequences. [Táfula’s zero-sum paper](https://arxiv.org/abs/2607.20753) studies infinite sets with conditions on distinct inputs. The progression results of [Shi and Dong](https://arxiv.org/abs/2607.20752v2) address a coloring problem. Their estimate for symmetric progressions does not impose the six-variable equation on independent choices of the six entries.

## Bounded priority check on 11 December 2026

I searched the primary identifiers and authors, the phrase “binomial equation”, weighted Sidon sets, property N, genus, the coefficient lists and linear-form Sidon sets and systems. I checked both branch catalogues and the issue and PR history. The earlier Sidon systems entry has a different quantifier. The earlier [progression thread](https://github.com/1337isnot1337/solved-conjectures/issues/1360) in this project concerns another conjecture in the same paper.

I checked arXiv, the later works returned by Semantic Scholar for the DTZ and Nathanson papers, author pages, aiXiv and indexed web results, Crossref and DataCite including Zenodo, figshare, ResearchGate and Valency. Other checks included the Omega directory and issues, Principia Math statements and solutions, Marshall’s releases and result paths, formal-conjectures, Open Math Agents, the Justin Sun Prize records, Mathlib, personal GitHub repositories, Hexagon, Palomar, MathDiscoveries, graph-theory-AI repositories, open-problems-catalog, count-ex-machina, OpenAI’s index, Wikipedia and indexed social results.

I found no earlier proof for either row, or for the general construction in (3). The checks are incomplete. Some publisher, author, OpenAlex and GitHub requests failed or were rate limited. Directory and keyword searches can miss results with other terminology. The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1447) records the discovery and follow-up.

## Proof checks

1. The strict gcd increase yields an invertible first coefficient after division at each stage. Dividing the residual coefficients by their own gcd leaves the equality relation unchanged.
2. The integer packing needs a bound for **differences** of coordinate sums. The bounds $`S(M-1)`$ and $`S(p^L-1)`$ ensure strict inequalities even with negative coefficients.
3. Earlier letters in the auxiliary coordinates are removed in full before division. Reading independently reduced digits in the presence of carries would be invalid.
4. Both coefficient lists have distinct subset sums. Thus injectivity is equivalent to avoiding every nontrivial solution in the source convention. The passage to arbitrary $N$ uses the gap between consecutive choices in (7).
5. The example at length eight marks a genuine limitation. Without the strict gcd step the proof cannot determine which first input to read.

## Finite replay

Run `python3 -I -B verify.py` with Python 3.12 or later. On 11 December 2026 the [script](verify.py) decoded all 15,625 triples for each of $`(u,L)=(1,2)`$ and $`(2,1)`$ in the six-term example, and 200 reproducible longer samples with $`(u,L)=(6,9)`$. It also constructed a 16-element set by applying three layers to the binary form $`(2,3)`$. It checked all $`16^5=1{,}048{,}576`$ ordered inputs of the ten-term example by separating the positive difference sets of the two partial sumsets after checking injectivity of each partial sum.

These are exact checks on finite examples. The proof uses no computation. I performed a self-review. This self-review predates the [Lean verification](../../docs/verification/shared-lean-20261218.md#binomialsidonweighted). There has been no independent mathematical review or external refereeing.
