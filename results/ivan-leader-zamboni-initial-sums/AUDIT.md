# Sources and checks for the initial sums question

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3186

## Statement and provenance

Ivan, Leader and Zamboni ask for one sequence of positive integers and one color. Every length $`k\ge1`$ must work, with coefficient one on the first and last terms and a free choice of one or two at each other position. At length one the only sum is $`y_1`$. The proof gives a strictly increasing sequence and works in any prescribed set of positive upper Banach density, with two replaced by any fixed integer $`q\ge2`$.

The question appears in three places.

* Ivan, Leader and Zamboni, *A Ramsey characterisation of eventually periodic words*, Section 4, Question 5, [arXiv version 2, p. 17](https://arxiv.org/pdf/2010.09081v2#page=17), [journal article](https://doi.org/10.1112/blms.12704).
* Ivan, [*Poset saturation and other combinatorial results*](https://www.repository.cam.ac.uk/items/c19de8e0-8b0d-4e02-870c-283e709a6ceb), Question 3.5, pp. 57–58.
* Ivan, [Question 7.1 in the collection for Imre Leader’s 60th birthday](https://arxiv.org/pdf/2310.18163#page=15), October 2023.

The original discussion explains why a variable first or last coefficient, or permission to skip terms, can obstruct such a conclusion. [Hindman, Leader and Strauss, Question 3.5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=11) asks for all nonempty finite subsums and also every consecutive triple with weights $`1,2,1`$. For example, our conclusion requires $`y_1+2y_2+2y_3+y_4`$ but imposes no condition on $`y_2+y_4`$. We make no claim about that separate problem.

## Comparison with earlier density theorems

* [Kra, Moreira, Richter and Robertson](https://doi.org/10.1007/s00222-025-01371-8) give an infinite set whose sums of up to a prescribed number of distinct elements lie in a common translate. [Hernández, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2505.15458#page=1), treats a finite list of linear forms of fixed arity evaluated on ordered tuples from one infinite set. [Li and Su, Theorem 10.2](https://arxiv.org/pdf/2610.39637#page=52), also fix the bound on the number of summands when producing blocks.
* [Hernández, Kousek and Radić, Theorems A and B and Corollary C](https://arxiv.org/pdf/2510.18788#page=2), allow unbounded lengths. In A and B the shifts can change with the length parameter. Corollary C gives infinite sets $`B_i`$ with $`B_1+\cdots+B_k\subset A`$ for every $`k`$. An infinite $`B_i`$ need not contain a pair $`y_i,qy_i`$, even for $`q=2`$. Choosing terms from those sets alone does not provide the independent dilations.
* We keep the initial segment condition, allow independent choices in its interior and use no added shift. The proof carries the positivity of a single integral on pairs from each length to the next. Its dimension stays fixed as the number of choices grows.

## Mathematical checks

To check the extension, put $`u=q-1`$. At length $`j`$ the intersection $`D`$ in the proof includes precisely the extra shifts possible from indices $`2`$ through $`j`$ at the next length. Changing the base by $`n`$ shifts the second point by $`-un`$ in (2). Expanding the new intersection at both points then gives (3). The first term is chosen by (4), before imposing any paired condition at the original base.

The following checks cover the analytic inputs.

1. [Host and Kra, Lemma 4.3 and Theorem 10.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), identify the factor and seminorm used in (5). Distality of the model is used only to lift a specified orbit while retaining the positive visits. The proof includes the semigroup argument. Passing to a typical point of the graph measure alone could change the set of visits.
2. The second marginal is bounded by $`q`$ times the invariant measure. No ergodicity of the power $`R^q`$ is needed. In the two cases of (5), invariance gives slopes $`-u(q+1)`$ and $`u(q+1)`$, the latter after splitting into residue classes. Both are nonzero. The projection in (6) has norm $`\|v\|_{U^2}^2`$. Restriction to lags divisible by $`u`$ costs at most $`u`$ in the nonnegative fourth-power average.
3. [Kra, Moreira, Richter and Robertson, Definition 4.3 and Lemma 6.11, (6.15)](https://arxiv.org/pdf/2504.06424#page=23), apply with $`k=3`$ to a continuous difference on the graph model and a continuous test on the product with translations $`R^u,R^{-u}`$. Their bound uses the $`L^1`$ norm of the conditional expectation. One never has to choose its values along a predetermined exceptional orbit.
4. [Ackelsberg and Jamneshan, Remark 1.3 and Theorem 1.5](https://arxiv.org/pdf/2504.07865#page=5), give the orbit limit on every finite nilsystem stage for the translation actions in (7). Increasing rectangles and squares are both Følner sequences. The marginal bounds justify the final $`L^1`$ passage.
5. The first step uses progressions of length $`q+1`$. For the extension, take a progression with endpoints $`j-uqh,j+qh`$ and put $`n=j+qh`$. Then $`j+un=q(j+uh)`$ and $`qj-un=j-uqh`$. The pair $`(n,j)`$ recovers the step $`h`$. The counting argument gives a positive lower bound independent of the continuous approximation in each step. No bound uniform over the entire induction is needed.

Three independent internal Codex readers each checked the complete proof on 27 December 2026, including the general $`q`$ and the original color statement. All three reported no mathematical gap. Each checked the lift of the orbit, the moving-interval estimates, the use of the generic-point bound, the two limiting averages and both positivity arguments. Their source had SHA-256 `246f14c5babdae63fc6cbf2029436c99614bbe9e4dc1aeff1572aabffc49b912`. The publication copy, SHA-256 `783486a2dc2cbcd3b06c30cf0a135da3f4bd1ca9732fe4332318cd06a0227448`, spells out two section references, adds the reference to Remark 1.3, distinguishes the progression lengths in the introduction and formats the mathematics for GitHub. Reversing the formatting recovered the text with just those editorial changes.

The proof uses no computational search. It has no Lean verification or external referee report.

## Search for an earlier resolution

On 27 December 2026 we checked the three source statements, the journal version and the discussion of stronger variants. Searches used the authors, the paper titles, the arXiv identifiers 2010.09081 and 2310.18163, the journal DOI and the terms *initial sums*, *initial segments*, *consecutive terms*, *finite sums*, *partition regularity*, *monochromatic*, *coefficients*, *weighted sums* and *ordered sumsets*. We checked recent work on density versions of Hindman’s theorem, the authors’ publication listings, arXiv full-text results, and citation records. The Semantic Scholar citation results for the original article led back to the birthday collection. Some additional citation queries were rate limited.

We also checked DataCite, including the Zenodo, figshare, ResearchGate and Valency results, the Omega tracker, Principia Math, Mathlib, Formal Conjectures, Open Math Agents, GitHub repository searches, the Justin Sun Prize, Hexagon, Palomar, OpenAI’s manuscript index, Lee Marshall’s list and the other result catalogues in the [venue guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md). Other matches on Zamboni concerned words. Matches on the birthday paper included the distinct question on Rado systems.

The catalogue and active-project searches on both branches, in issues and in pull requests located no duplicate. Each of the three readers also searched for previous solutions. These checks found no earlier answer to the stated question. They do not establish priority.
