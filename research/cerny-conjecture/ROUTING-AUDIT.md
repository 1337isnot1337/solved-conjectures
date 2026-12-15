# Review of the two-position theorem

**15 December 2026 UTC.** A second OpenAI Codex worker reviewed the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/39c936d3f7ac3a449428b835dbf7a37a2fe3b9e9/research/cerny-conjecture/TWO-POSITIONS.md) for [issue 2484](https://github.com/1337isnot1337/solved-conjectures/issues/2484). The [revised proof](TWO-POSITIONS.md) is a partial result on Černý's conjecture. No external refereeing or Lean verification.

## What the theorem contributes

[Volkov's survey](https://arxiv.org/abs/2508.15655) asks for a reset word of length at most $`(n-1)^2`$ whenever some word maps all states to one state. The result here requires a connected family of letters moving only two or three states each by a single cycle, and one singular letter. A three-cycle is charged one letter in the given direction. Its inverse may cost two.

The key quantity is the cost of reaching a prescribed pair from **any** occupied set with $r$ holes. The uniform bound $2r$ is sharp for path transpositions. It works at every image size and can be summed after arbitrary rank drops. Thus the reset bound needs neither an additional rank condition nor a separate synchronization assumption in this class. The path example at the end of the proof explains why short backward extension by a permutation word followed in reverse action by the singular letter would be too strong. The proof makes no claim that the reset bound is sharp for this class.

## Proof audit

* **What a move preserves.** For the cycle $`(x\,y\,p)`$ the occupied pair $y,p$ goes to $p,x$ in one step, while $x,p$ goes to $p,y$ in two. Only the occupancy at the end of the move matters. Keeping both directions with their actual costs leaves every component strongly connected after deleting $p$.
* **Empty component.** A supporting clique meeting that component can only touch the rest of the graph at $p$. The path sending the token from $p$ to $q$ leaves the outside tokens and holes unchanged. The shortest return from an outside token uses only outside holes internally and fixes $q$.
* **Distance one.** The original wording counted all vertices pointing to $p$ as initial holes even when $d=1$. In that case occupied predecessors are possible. Only the $t$ expensive heads on the second path need counting. They are distinct holes in $Y$, so $t\le h\le r$. The revised text uses the initial holes in $X$ only for $d\ge 2$, when all predecessors of $p$ really are empty.
* **Saving one step.** Nonconsecutive expensive arcs on a simple path have disjoint endpoints. Acting twice on the later triple first deposits a token at its head. Acting twice on the earlier triple restores $p$ without touching this head. Four letters replace at least five. In the remaining excess case there are exactly two expensive arcs, and they are consecutive.
* **Reversing the targets.** In the excess case $d=r-1$. For $d\ge 2$, the changed first path has the same penultimate vertex $y$. For $d=1$, the only original holes are $p,q$, and the second hole alongside $q$ after the first move is some initially occupied $y$. Starting instead with $`(y\,q\,p)`$ leaves precisely $y,p$ empty. A second excess in either case would supply $`(y\,p\,q)`$, a one-letter replacement for the first route's final two-letter move. This contradicts minimum cost for that arc. The argument never assumes that both orientations are available.

## Comparison with previous results

The nearest bound I found is Jakub Ruszil's [*Synchronizing Automata with Coinciding Cycles*](https://doi.org/10.1007/978-3-031-33264-7_17), DLT 2023. See [his thesis, §4.1, Lemma 6 and Theorem 6](https://ruj.uj.edu.pl/server/api/core/bitstreams/65342bff-04bc-4ace-aa9b-9138a03adf52/content#page=42) and [Volkov, item D5](https://arxiv.org/pdf/2508.15655#page=19). Ruszil routes a specified pair to another in at most $6n$ letters, then uses a fixed singular letter for successive compressions. This gives synchronization and length at most $`1+(6n+1)(n-2)`$.

For $n\ge 4$ the family here fits that setting. Retain an inclusion-minimal connected subfamily. It has at least two supports, and none is contained in another because deleting it would preserve connectivity. The nonempty intersection of two supports is either a single state or two consecutive states of both three-cycles. Either intersection induces a directed path for each letter. Thus synchronization and the repeated use of a collision pair are already known. The improvement here is the sharp $2r$ cost when the starting pair can be chosen from a set with $r$ holes. For a set of size two this gives $`2(n-2)`$, and larger images get progressively shorter budgets. This dependence on image size is what yields the conjectured coefficient and the exact quadratic bound. Longer cycles in Ruszil's class remain outside the proof.

Other comparisons:

* [Gonze et al.](https://arxiv.org/abs/1704.04047) study pair digraphs for general permutation automata, including examples of quadratic diameter. The linear bound here uses actual letters of support at most three.
* [Zhu](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34) assumes all letters have rank at least $n-1$ and obtains $`2n^2-7n+7`$ under a transitive group hypothesis. Here the singular letter may have any rank below $n$.
* [Thompson](https://hexagonmath.org/2611.01512v2) assumes a regular action on a cluster with uniform entry into it. For example, take path transpositions on at least five states and the idempotent mapping state 2 to 1 and fixing the others. No permutation letter can be in a family driving all states into a proper cluster under every sufficiently long word, since repeating that letter preserves the full image. The idempotent alone fixes multiple states and cannot act transitively on a cluster containing its image. On the full state set, each transposition is nonidentity and has fixed points, incompatible with a regular action.
* In this same example the [weighted characteristic-polynomial test](https://github.com/lefttosolve2/open-math-agents/pull/263846) cannot apply. For a convex combination to have column sums one, the idempotent must have zero weight. The remaining matrix has trace $n-2$, so the second leading coefficient after dividing its characteristic polynomial by $X-1$ is $3-n$, which is negative.

## Bounded source search

I checked the [original issue screen](https://github.com/1337isnot1337/solved-conjectures/issues/2484), both catalogues, open and closed issues and pull requests, the authors' publication records, arXiv, Crossref, OpenAlex citations of the pair, coinciding-cycle and transitive-group papers, and 136 DataCite records across both result pages. Searches included Černý and Cerny, reset thresholds, transpositions, three-cycles, small supports, pair digraphs, permutation automata and coinciding cycles. I found no earlier proof of this routing bound or of the reset bound for this whole class.

The bounded check included GitHub and indexed searches across the project's listed venues, including Omega, Principia Math, formal-conjectures, Mathlib, Open Math Agents, Lee Marshall's releases, Formalpedia, the Justin Sun Prize, personal proof repositories, Graph Theory AI, OpenAI's manuscript index, Hexagon, Palomar, mathdiscoveries.org, aiXiv, Conjectures.io and other problem and forum indexes. The [JSP-000022 review](https://github.com/TheJustinSunPrize/awards/pull/5057#issuecomment-6437978623) distinguishes the assumed length bounds from the missing existence argument. The [one-cluster preprint](https://arxiv.org/abs/2607.19675) concerns a different hypothesis. Some venues could only be searched through indexes. Semantic Scholar was rate-limited. This search establishes no absolute priority.

## Reproducible checks

Run `python3 check_two_positions.py` from this directory. The program enumerates inclusion-minimal connected families on labeled states, retaining each orientation separately. At most $n-1$ letters are needed because each edge of a spanning tree can be covered by a single support. More letters can only shorten a route. Breadth-first search uses the given forward letters on whole subsets. It checks every occupied set of size at least two and every target pair, as well as exact distances for the path examples.

| States | Minimal families | Set and target tests |
| ---: | ---: | ---: |
| 2 | 1 | 1 |
| 3 | 5 | 60 |
| 4 | 64 | 4,224 |
| 5 | 1,045 | 271,700 |

These small-order checks are independent diagnostics. The written proof covers all orders.
