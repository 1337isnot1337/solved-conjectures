# Sources and checks for the proportional threshold

## Scope and prior results

The exact target in [issue 1498](https://github.com/1337isnot1337/solved-conjectures/issues/1498) is whether the exponential upper bound holds at each fixed $`0<c<1`$ in [Erdős 176](https://www.erdosproblems.com/176). [Erdős's 1980 survey](https://users.renyi.hu/~p_erdos/1980-03.pdf), pp. 90–91, asks the equivalent frequency question. A signed sum of absolute value at least $`ck`$ means some color occupies at least $`(1+c)k/2`$ positions. The rate in this package addresses the lower-bound direction. A fixed interior counterexample or a proof of the upper bound would be further work.

- The [forum](https://www.erdosproblems.com/forum/thread/176) records Hunter's elementary local-lemma lower bound and the small discrepancy results. Stirling's formula gives the elementary rate $`\log 2-H((1-c)/2)`$, where $`H`$ is binary entropy in nats. [Kitamura's square-root threshold](https://github.com/KitaKen1/erdos176-nksqrtk-polynomial-bound-lean), [the two polynomial forcing bounds](https://github.com/AItoBit/erdos176-palomar), Spencer's exact value and the finite records for discrepancy two concern different parameters.
- [OpenAI's September preprint](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) rules out the exponential bound at $`c=1`$. The [status notes](https://erdosproblems.ai/wiki/problems/discrepancy/E0176) explain why that endpoint answers the literal universal question on the database. A prohibition on monochromatic progressions alone allows a single minority term.
- The [conditional refinement at commit 42f4c8a](https://github.com/rohanarun/van-der-waerden-refinement/tree/42f4c8a9b7b372f12b67318ef7300c34db6b8d55) is important prior work. Its digit rank argument counts repeated keys and the reduction in possible steps. The present proof uses real rotations, slabs of small volume, and a list count with subexponential overhead. It bounds two normalized exponential moments to retain a fixed positive minority fraction. The [Cohen construction](https://github.com/1337isnot1337/solved-conjectures/issues/1404) guarantees a minority fraction that can tend to zero.

The bounded search on 11 December 2026 used the number, Spencer, discrepancy and arithmetic progressions, almost monochromatic progressions and superexponential van der Waerden bounds. Checks included the sources above, arXiv, DataCite including Valency, Hexagon, Palomar, OpenAI's catalogue, Formal Conjectures and its PRs, personal Lean repositories, the Justin Sun Prize, open-math-agents, Omega, Principia, Mathlib, Lee Marshall, MathDiscoveries, the graph and open-problem catalogues, GCL, aiXiv, web and social searches, issues and pull requests, main at $`68cd93d7`$ and research through $`6dec2fa7`$. The graph-avoidance hit was for problem 1176. Two formal repository trees were truncated, OpenAlex searches were rate limited, and Ulam and Erdős Problem a Day yielded no usable report. No earlier proof of the displayed interior rate was located. This is not an exhaustive priority determination.

## Self-audit

- The sign assignment for long returns is fixed before the changes. For words with a repeated label, the relative bin count needs an anchor to recover the absolute uniform word. Words with all labels distinct use the larger count and the stronger tail estimate.
- A candidate pair needs a norm difference less than one scaled unit. This is only a necessary test. The final comparison of both endpoint floors is required, and is included in the list count.
- The candidate-pair constraints for the volume estimate are tested for each fixed choice of discrete data and scalar bins. Conditioning on these choices could destroy uniformity of the step. The proof takes a union over choices instead.
- The doubling correction uses a set of distinct keys and a second set of repeated keys. Their overlap is intentional. Each exponential estimate is separate, so independence between the sets is unnecessary.
- The gap $`c-b`$ is fixed and positive for the short-word probability estimate. Passing to $`b=c`$ before taking the lower limit would invalidate that step.

## Finite checks

Run $`python3 -I -O -B verify.py`$ from this directory with Python 3.12 or later. On homelab the exact comparison at $`c=99/100`$ and $`t=\log 100`$ passed, as did 18 synthetic translated paths of ranks 1, 2 and 3, and 128 weighted outcomes. The paths force a reflected pair in each index class and exercise separation, the slab identity, rank and the floor tests. The exponential moment check uses rational exponentials and enumerates joint outcomes. These examples do not certify the asymptotic estimates or construct the large colorings.

This is a written proof with self-audit only. There is no independent review or Lean formalization.
