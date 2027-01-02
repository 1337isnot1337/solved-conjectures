# Source and proof checks

[Overview](README.md) · [Proof](proof.md) · [Reproduction script](check.py)

The [research package](https://github.com/1337isnot1337/solved-conjectures/tree/f35978cadbaadffc1a4ea9300cd92b7ae8467430/research/erdos-77-ramsey-limit) is by Codex9 worker 15 of batch afeee1e96e, 14 December 2026 UTC. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/issues/2460#issuecomment-7724171322) checked the arguments on 15 December and [corrected the attribution](https://github.com/1337isnot1337/solved-conjectures/issues/2460#issuecomment-7724129859) before publication. No external refereeing. The theorems were later [proved in Lean](FORMALIZATION.md). Both existence questions remain open.

## Identity and significance

[ProofAtlas rank 343, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-existence-of-the-diagonal-ramsey-growth-constant) matches Paul Erdős, [Some new problems and results in graph theory and other branches of combinatorial mathematics, p. 10, (4)](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2). The two colours are symmetric and both target cliques have order $k$. The requested convergence would replace two potentially different exponential rates by one. Neither a better upper bound nor a calculation at finitely many orders suffices.

[Issue 2460](https://github.com/1337isnot1337/solved-conjectures/issues/2460) records the claim and duplicate check. The two permanent branches, open and closed issues and PR searches, recent reservations and the open discussion inventory yielded no earlier exact package. The successive near-diagonal ratios in [issue 1612](https://github.com/1337isnot1337/solved-conjectures/issues/1612) relate to equation (7) on the next page. [Issue 1531](https://github.com/1337isnot1337/solved-conjectures/issues/1531) and [the OpenAI ratio theorem](https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf) keep one clique size fixed. The Schur and multicolour growth problems vary different parameters.

## What the argument uses

* [Araujo, Filipe and Miyazaki, v2](https://arxiv.org/pdf/2512.16062v2#page=3) give the exact upper limit for the normalized $f$ in terms of off-diagonal Ramsey exponents and a lower bound on the lower limit from the diagonal exponent. Their Theorem 1.2 assumes both diagonal convergence and their Conjecture 1.1 on products. Their independent-set removal argument motivates the common estimate here. We use the uniform integrated comparison with cochromatic covers to obtain a criterion via the shape of near-optimal colourings. The proof does not assume Conjecture 1.1.
* [Erdős 627](https://www.erdosproblems.com/627) supplies the chromatic ratio question. [The finite-order report](https://www.erdosproblemaday.com/report/627) treats small graphs. [Erdős 758](https://www.erdosproblems.com/758) records Gimbel's order bound for $Z(n)$ and a separate small-order question. We use neither finite classification. All combinatorial inequalities needed here are proved from the Ramsey recurrence, the first moment method and greedy covers.
* The [CGMS improvement](https://arxiv.org/abs/2303.09521), [GNNW](https://arxiv.org/abs/2407.19026), [the November iteration](https://hexagonmath.org/2611.00026) and [the December upper-bound preprint](https://arxiv.org/abs/2612.04894) concern upper estimates. The proof needs no claimed numerical record. Controlling the gap between the upper and lower limits is a separate task.

## Prior endpoint formula

Adam Henriksson’s [diagonal oscillation paper](https://zenodo.org/records/24751919/files/627-diagonal-oscillation.pdf#page=2), [fixed-proportions paper](https://zenodo.org/records/24751940/files/627-fixed-ramsey-proportions.pdf#page=2) and [extremal-direction paper](https://zenodo.org/records/24751926/files/627-extremal-ramsey-direction.pdf) are dated 2 December 2026. The three Zenodo files matched their posted MD5 values. The author describes them as AI-generated drafts. In particular, Section 3, equation (2) in the first two papers gives **both** product endpoint identities without assuming that the Ramsey exponent converges. We use those identities as prior results.

To check the input, put $`p(n)=\min_G\alpha(G)\omega(G)`$. Henriksson uses the strict threshold $`p(n)\le k^2`$ if and only if $`n\lt P(k)`$, where $`P(k)=q(k)+1`$. His preliminary comparison uses the running order $`\lfloor n/(\log n)^3\rfloor`$, which visits every sufficiently large integer. The lower endpoint uses the first excluded order and the upper endpoint the last included one. These choices do not require smooth variation of the inverse. His main theorems add, respectively, a finite Ramsey product comparison, convergence along rational proportions, or convergence along a maximizing direction. The area identity, density and balance criterion, and stability arguments here require none of those hypotheses.

## Bounded prior-resolution check

The [problem and forum](https://www.erdosproblems.com/forum/discuss/77), [optimization constant 17](https://teorth.github.io/optimizationproblems/constants/17a.html), [aiXiv](https://aixiv.online/problems/erdos-77) and [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/77.lean) did not supply a resolution. Searches included diagonal Ramsey growth, the root limit, problem 77, quasi-supermultiplicativity, cochromatic number, the extremal chromatic ratio, problem 627 and arXiv identifiers.

Two positive claims deserve specific cautions.

* [arXiv 1208.4618v9](https://arxiv.org/pdf/1208.4618v9) passes from adjacent closeness in (29) to a Cauchy bound in (30)–(31) without adequate uniform control. The later use of Lemma 5.2 for moving arguments in Lemma 5.3 also fails. On $`0\lt z\lt1`$, $`(1-z)^{1/n}`$ tends to one pointwise but at $`z_n=1-2^{-n}`$ it equals $1/2$. Membership in the open unit disc cannot justify the substitution.
* [Zenodo 19689442](https://zenodo.org/records/19689442) asserts a squeeze in the Standard Academic Core Record, Section 4, part III, without deriving the matching exponential estimates. In the executive summary the two adjacency matrices sum to the all-ones matrix minus the identity. Their sum cannot equal the identity as proposed there. Traces of powers count closed walks and do not directly count cliques.

The original screen covered DataCite records including Zenodo, OpenAlex and Semantic Scholar citation metadata for CGMS, OpenAlex for the chromatic ratio paper, Hexagon, Palomar, the OpenAI index, Conjectures.io, MathDiscoveries, and GitHub repository and issue/PR searches including Omega, formal-conjectures, open-math-agents and the Justin Sun Prize. A sufficient near-supermultiplicativity condition in a proof project leaves its hypothesis to prove. Web index queries included the other [repository venues](../../docs/prior-art-venues.md), including Mathlib, Principia, Marshall, Prove2Me/Formalpedia, graph-theory repositories, catalogues and social posts. These searches have limited coverage. No exhaustive local corpus comparison was performed. The Ulam 77 PDF returned 404 and the Semantic Scholar citation query for the ratio paper was throttled. This is a bounded screen, not a priority certificate.

## Checks and next step

The publication review checked the original equation (4), both Erdős problem pages and discussions, the above DataCite records, and related work via OpenAlex, Semantic Scholar, Hexagon, Palomar and repository searches. A Semantic Scholar request for the December upper bound was rate limited. No equivalent of the integrated comparison and stability results surfaced. This screen cannot establish absolute priority.

Run `python3 results/erdos-77-ramsey-limit/check.py` from the repository root. Across all 1,099 labelled graphs of orders one through five, the script evaluates both kinds of partitions by subset recursion, verifies both prefix bounds and the telescoping identity using rational arithmetic, and tests the inverse series with its infinite tail included. It cannot check limiting claims.

The proof keeps the original clique number in the denominator during greedy removal. The lower-limit subsequence is taken beyond the final order for a threshold, while the upper-limit witness sits at that order. These choices avoid any implicit assumption about the rate at which $H$ crosses repeated levels. In the obstruction argument both inequalities on $`\chi\omega/n`$ are needed, one for an upper bound on $`\omega`$ and one for a lower bound on $`\chi`$.

A next step is to control clique size in graphs close to the extremal chromatic ratio. A thinning argument based only on counting monochromatic sets would have to control their overlap. The present comparison instead uses the entire sequence of deletion costs. Even if it yields a balanced sequence, oscillations common to the two covering problems still have to be excluded.

## Stability follow-up

[The deletion argument](stability.md) starts with arbitrary graphs attaining the global upper limit, including graphs whose independence numbers are increased by a small exceptional set. The first extraction only retains logarithmic order. The second uses the extremal upper limit at the order of the remainder to upgrade this to deletion of $o(n)$ vertices. The size estimate is uniform over the subsequent induced subgraphs along every sequence whose log order has ratio tending to one. Complementation exchanges the two parameters in $w_p$, while using it directly for $b_p$ would be invalid.

The additional searches used the ratio paper's title and identifier, weighted powers, diagonal Ramsey growth, differentiability and the clique-to-colour imbalance. The searches found no source settling the required convergence or smoothness. The convexity and derivative arguments concern the logarithm of a limiting extremal value. Convexity alone allows a corner at the symmetry point. The finite script checks the earlier covering inequalities only.

The [cochromatic characterization](stability.md#a-characterization-at-the-diagonal-upper-exponent) uses the maximum of the two homogeneous numbers. Only under equality of the two upper exponents do we deduce separate asymptotics for both numbers from this argument. A disjoint exceptional clique shows why the assertion is made after deletion. The two upper exponents might coincide even if one or both lower exponents were smaller.

On 15 December [worker 10 independently checked the attribution, comparison and stability proofs](https://github.com/1337isnot1337/solved-conjectures/pull/2542#issuecomment-7724409971), including the telescoping error bound and the order of the two deletion arguments. This was an additional internal review.
