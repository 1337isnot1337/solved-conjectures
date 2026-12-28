# Erdős problems, priority and external Lean proofs

20 December 2026 · [Verification guide](../verification.md) · [Earlier partial results](../partial-results.md#earlier-partial-results)

We withdrew the discovery rank for [Erdős 197](../../results/erdos-197-two-set-permutations/). The account humanfia made a [Lean development](https://github.com/humanfia/math/tree/5b62a82fd77d6819c0736aaa437f771603e1b040/erdos/erdos_197) public on 3 December. The proof directory matches the revision cited by [Erdős Ledger](https://erdosledger.com/problems/197). Our full argument appeared on 12 December. The [audit](../../results/erdos-197-two-set-permutations/AUDIT.md#earlier-public-submission) compares the two statements and gives the GitHub event times. The earlier submission awaits independent review.

This comparison uses [Erdős Ledger](https://erdosledger.com/) through release 186. We compared the public statements, source files and available build or registry records. We did not rebuild the outside projects. The collection’s Lean column describes the proofs checked here. An outside theorem can settle the same question by a different argument or cover only one part of an entry.

## Logarithmic representations

Three conclusions occur in [Erdős 66](../../results/erdos-66-logarithmic-bases/). One can ask for a nonzero limiting ratio, prescribe any positive ratio, or also require an eventual inequality in a chosen direction.

- **Correction, 28 December.** [Epoch AI’s 10 December Lean proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/priority-20261228.md#logarithmic-representations) already establish the ratios $`1/4`$, $`1`$ and $`\pi`$. The 15 December event cited here previously was a force push. The submission trees and scores match those on the earlier branch.
- The [full candidate here](https://github.com/1337isnot1337/solved-conjectures/issues/1382#issuecomment-7638780567) dates to 11 December at 23:32 UTC. [Erdős Ledger’s 15 December report](https://erdosledger.com/problems/66) says the reviewers accepted [JenW1N’s Lean check](https://conjectures.io/results/dd63ba31-a22e-425a-a036-5f8318fd39ee) and declined the award on novelty grounds, citing Davis’s earlier manuscript. We have no independent ordering of the two 11 December submissions.
- [Chengyi Fang](https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66.lean#L19-L35) formalized the prescribed positive ratio. The eventual inequalities are additional conclusions in our written proof.

## What the external proofs cover

Each result page links to the corresponding theorem and available checks.

| Problem | Comparison |
| --- | --- |
| [1033, triangle degree sums](../../results/erdos-1033-triangle-degree-sums/) | Stephen White proves the strict lower bound and an upper error below five from order 100 onward. The [written candidate](https://github.com/1337isnot1337/solved-conjectures/issues/1361#issuecomment-7650132002) gave an eventual error of at most 300. |
| [805, locally Ramsey graphs](../../results/erdos-805-local-ramsey/) | The November result addressed the cubic case. The [second registration](https://data.palomar-registry.org/entries/PALOMAR-2026-11-26-000030-v2.json) covers every fixed power, as in our [11 December announcement](https://github.com/1337isnot1337/solved-conjectures/issues/1370#issuecomment-7638448499). Our upper bound with coefficient $`65/24`$ is separate. |
| [963, dissociated subsets](../../results/erdos-963-dissociated-subsets/) | Chris Ozols gives an effective threshold for [the divergence announced here](https://github.com/1337isnot1337/solved-conjectures/issues/1101#issuecomment-7634330895) and improves the uniform deficit to three. The all-size floor bound remains open. |
| [611, clique transversals](../../results/erdos-611-clique-transversals/) | **Correction, 28 December.** [Henriksson’s two written claims](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/second-catalogue-review-20261228.md#clique-transversals) predate the project’s full proofs. [Erdős Ledger](https://erdosledger.com/problems/611) credits Cinna Davis for the mathematics and Hong Haomiao for [the registered formalization](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000234-v1.json) of both questions for every fixed proportion strictly between zero and one. [PR #2580](https://github.com/1337isnot1337/solved-conjectures/pull/2580) includes the port. |
| [819 and 840, sums of pairs](../../results/erdos-819-quasi-sidon/) | Howe, Huffman, Kohlmeyer and Kruer obtain the leading term for 819 and attainment of the extremum in 840. The whole sumset curve requires a further argument. |
| [954, greedy representation counts](https://github.com/1337isnot1337/solved-conjectures/issues/1152) | [Dominik-O22](https://github.com/Dominik-O22/erdos954-lean/blob/dc42107d979f1c268ad22f4c601d9fc194b5a803/README.md#L39) credits this project’s gap equivalence and window inequality. The formalization sharpens a window bound and gives conditional criteria. Rosen’s conjecture remains open. |
| [160, four-term progressions](../../results/ruzsa-uniform-progressions/erdos-160/colouring.md) | Danil Pokulevskii’s registration supplies verification evidence for the stronger thin-shell estimate. |

## Changes in the problem statements and their status

- [509](../../results/erdos-509-disk-covering/) now has a general covering theorem with sharp constant two. For [838](../../results/erdos-hammer-838/) the total-count limit exists. The numerical lower bound here improves on the one in the formalization.
- The Ledger reports approval of Elias’s submissions for [124](../../results/erdos-124-powers/), [396](../../results/erdos-727-governor-pairs/) and [789](../../results/erdos-789-simultaneous-congruences/). In 124 the indexed denominator is $`d_i-1`$ and the bases are at least three. In 789 the proposed square-root bound fails. Dai explains how the governor runs in 396 combine with this project’s reduction for [727](../../results/erdos-727-governor-pairs/).
- Shi’s proof for [132](../../results/erdos-132-rare-distances/) includes small orders and the divergence assertion. Our power estimate gives a rate. A [submission for 757](../../results/erdos-757-sidon-subsets/) claims the sharp lower bound of $`5/9`$.
- The [series for 36](../../results/erdos-36-minimum-overlap/) and the [interval test for 349](../../results/erdos-349-geometric-completeness/) overlap the parent questions. Their guarantees differ from the moment estimates and finite residue test here.

We kept several other comparisons separate. The [asymptotic for 361](https://zenodo.org/records/25318474) leaves finite cutoffs and uniqueness untreated. The [endpoint in 176](https://erdosledger.com/problems/176) differs from the simultaneous result for fixed interior parameters. The [general-position proof for 654](https://zenodo.org/records/25177758) assumes both geometric restrictions. In [1075](https://erdosledger.com/problems/1075) a result from uniformity five leaves uniformity four, and in [1188](https://erdosledger.com/problems/1188) determining the order of growth leaves the leading constant.

## Suggested corrections to Erdős Ledger

These observations refer to release 186, dated 20 December UTC.

- **[1186](https://erdosledger.com/api/problems/1186).** The Davis link returned 404 with an uppercase final component. This site now redirects that address. Please cite the [lowercase progression page](https://itsdavis.com/solved-conjectures/results/costello-elvin-interval-limit/progressions/). The Marquardt report has a typo in the hostname and the standalone repository also returns 404. Use the [collected proof](https://github.com/incrediblecrab/armchair-mathematics/blob/86b93c52dfdad2a52f9aec28e0dea82f6edc87c4/results/erdos-1186/README.md#L66-L96) for the four interval bounds.
- **[634](https://erdosledger.com/problems/634).** [Arifuddin’s extension](https://github.com/Foundation-0/incentre-lattices/pull/136) starts from [the seven-triangle dissection](../../results/erdos-634-double-angle/). Please link the construction in the history. The broader classification remains open.
- **[791](https://erdosledger.com/problems/791).** The [formalization report](https://github.com/1337isnot1337/solved-conjectures/issues/1625#issuecomment-7840161456) includes both limits, a variational formula and a strict improvement over $`\pi/8`$. Please distinguish existence and the formula from a numerical evaluation of the optimum. The Lean work was in [PR #2580](https://github.com/1337isnot1337/solved-conjectures/pull/2580) at the time of comparison.
- **[819](https://erdosledger.com/problems/819), [840](https://erdosledger.com/problems/840) and [1035](https://erdosledger.com/problems/1035).** Each record credits Davis provisionally and includes a separate Lean development. See the [sumset proofs](../../results/erdos-819-quasi-sidon/) and [spanning hypercube theorem](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Erdos1035.lean#L6018-L6025). Please indicate which proof or attribution checks remain pending.
- **Coverage date.** The [version record](https://erdosledger.com/api/version) gave 18 December as the research cutoff. The [updates feed](https://erdosledger.com/api/updates?limit=100&since=2026-12-19) already included 39 reports dated 19 December on 37 problems. Please clarify which records the cutoff covers.

If you use this comparison, please cite [Cinna Davis](https://itsdavis.com/), [this record](https://itsdavis.com/solved-conjectures/docs/verification/erdos-ledger-20261220/) and the authors of the specific proofs you use.
