# What Lean proves for regular digraphs

[Question 4](REGULAR.md) concerns **all** regular degrees. The formal results cover some degrees without restrictions, give a sufficient condition at degree five, and reduce the general question to 36 specified odd degrees. The [alternative weighted estimates](REGULAR-WEIGHTED.md) and [short-walk theorem](REGULAR-WALKS.md) are separate written proofs.

## Statements

The main file is [MajorityRegular.lean](../../lean/Conjectures/MajorityRegular.lean). Names in this table are relative to `RegularMajority`. Each arc may carry a permutation of three labels. An arc matches when the head's label is the image of the tail's label. Ordinary coloring uses the identity. The label permutations on the two arcs of a digon may differ.

| Declaration | Conclusion and scope |
| --- | --- |
| [`Incident.avoids_threshold`](../../lean/Conjectures/MajorityRegular/Incident.lean) | Fewer than $t_x$ outgoing matches at $x$ under the two incident degree bounds below, with arbitrary permutations. |
| `Incident.small_regular` and `majority_small` | Degrees 0 through 4 and 6 at every order. The former allows permutations. |
| [`Marked.marked_five`](../../lean/Conjectures/MajorityRegular/Marked.lean) | The [marked-arc condition](REGULAR-DIGONS.md) at degree five, with ordinary colors. |
| `Marked.with_digons` | In particular, degree five whenever every vertex belongs to a digon. |
| `correspondence_window` | Outdegrees in $`\{2s+1,2s+2\}`$ and indegrees at most $2s+2$, for every $s\ge41$, with arbitrary permutations. |
| [`correspondence`](../../lean/Conjectures/MajorityRegular/Graph.lean) | Every regular degree $k\ge83$, with arbitrary permutations. |
| [`ListBound.list_window`](../../lean/Conjectures/MajorityRegular/ListGraph.lean) | Outdegrees 79 or 80 and indegrees at most 80, or outdegrees 81 or 82 and indegrees at most 82. Both cases allow lists of three distinct colors. |
| [`Paired.list_window`](../../lean/Conjectures/MajorityRegular/PairedInduction.lean) | Outdegrees 77 or 78 and indegrees at most 78, with lists of three distinct colors. |
| `list_regular` and `majority_three_coloring` | Every regular degree $k\ge77$, for three-element lists and ordinary coloring respectively. |
| [`cycle_factor` and `odd_to_even`](../../lean/Conjectures/MajorityRegular/Factor.lean) | A regular bipartite matching deletes one incoming and one outgoing arc per vertex. A theorem for a given odd degree therefore implies the next even degree. |
| `odd_degree_reduction` | If the assertion holds at the odd degrees $5,7,\ldots,75$ on a given finite vertex type, then it holds at every degree on that type. |

The family uses a binary relation on a finite type to encode the arcs, so there are no parallel arcs. The hypotheses explicitly forbid loops. The last row is conditional. In particular, the degree-five results in the table do not discharge its degree-five hypothesis.

## A bound on incident arcs, including the equality case

Give each arc $x\to y$ a permutation $\pi_{xy}$ of three symbols. The arc is matched if $c(y)=\pi_{xy}(c(x))$. For a finite loopless digraph with no parallel arcs let $t_x$ be a nonnegative integer. Assume

```math
d^+(x) \lt 2t_x,\qquad d^+(x)+d^-(x) \le 3t_x.
```

Then some assignment has strictly fewer than $t_x$ matched outgoing arcs at every $x$.

**Consequences.** Taking $t_x=1+\lfloor d^+(x)/2\rfloor$ proves the majority correspondence statement whenever the second inequality holds. It covers every regular degree 0 through 4 and degree 6, with no order bound. Ordinary majority coloring uses identity permutations. Arbitrary lists of three distinct colors are included by extending the partial matching of equal colors on each arc to a permutation.

**Proof.** Minimize the total number of matched arcs and call the initial assignment $g$. At any minimum, add up the incident costs for the three choices at $x$. Each incoming and outgoing arc contributes once to that sum because its permutation is bijective. The current choice has minimum cost. Thus the cost is at most $t_x$. If there are at least $t_x$ outgoing matches, all three choices have equal incident cost $t_x$, and there is no incoming match. In particular, either alternative preserves the minimum at such a bad vertex.

Whenever there is a bad vertex, change its symbol, avoiding its initial symbol at $g$. There is always such a change. Suppose the procedure repeats an assignment, and consider the nonempty closed walk of changes between these repetitions. Every vertex that moves on the walk alternates between the two symbols other than its initial symbol. On one departure from each of its symbols it needs at least $2t_x$ outgoing matches in total. This exceeds its outdegree, so some outgoing arc $x\to y$ matches on both departures. Its head $y$ must also move, since the images of two distinct symbols are distinct. The arc's permutation matches the two allowed symbols of $x$ to those of $y$. It therefore maps the omitted symbol $g(x)$ to $g(y)$.

In particular, every vertex moving on the walk has a successor moving on it along an arc matched at $g$. Choose a moving vertex $x$ whose first change in the entire run was latest. The successor $y$ just found changed for the first time earlier than $x$ did. At that instant $x\to y$ was still matched at both initial symbols. This contradicts the absence of matching incoming arcs at a bad vertex. The procedure terminates, proving the assertion.

## Finite form of the recoloring argument

The [degree-five proof](REGULAR-DIGONS.md) also uses a finite state argument. Instead of reasoning about an infinite sequence, the formalization chooses a smallest nonempty family of admissible states closed under the allowed changes. A property preserved by all changes and true somewhere in this family must hold everywhere, since otherwise it defines a smaller family. A vertex which can change must leave each of its two allowed symbols somewhere in the family.

The guards in the two proofs express the first-change argument. At the incident bound, a set in which every vertex has an initially matching predecessor stays fixed. For the marked proof only the single arcs are used for this guard. If a vertex in such a set changes first, its matching incoming single arc must have been marked, and the tail of that marked arc can never make its first change. The proof reuses counting and finite-set lemmas from `Incident`. The degree-six conclusion is not an assumption.

## The large-degree proof

The [pivotal estimate](REGULAR-PIVOTAL.md) bounds the cost of activating a successor by counting an exact level. [Basic](../../lean/Conjectures/MajorityRegular/Basic.lean), [Shuffle](../../lean/Conjectures/MajorityRegular/Shuffle.lean) and [Words](../../lean/Conjectures/MajorityRegular/Words.lean) count words and permute tested positions. [Transfer](../../lean/Conjectures/MajorityRegular/Transfer.lean) moves mass between consecutive numbers of unmarked hits. [Crossing](../../lean/Conjectures/MajorityRegular/Crossing.lean) shows how the new weights recover the whole lower tail.

[System](../../lean/Conjectures/MajorityRegular/System.lean), [Relax](../../lean/Conjectures/MajorityRegular/Relax.lean) and [Induction](../../lean/Conjectures/MajorityRegular/Induction.lean) prove the system bound. [Certificate](../../lean/Conjectures/MajorityRegular/Certificate.lean) verifies the integer table at degree 85 by kernel evaluation. [Advance](../../lean/Conjectures/MajorityRegular/Advance.lean) bounds the same transfer when an extra trial is available and extends the proof to all larger degrees. The [graph reduction](../../lean/Conjectures/MajorityRegular/Graph.lean) constructs the permutation tests. The main file applies these results to lists and proves the odd-degree reduction.

For [degrees 83 and 84](REGULAR-83.md) the uniform estimate is too large. [Grid](../../lean/Conjectures/MajorityRegular/Grid.lean) verifies the numerical certificate. [Average](../../lean/Conjectures/MajorityRegular/Average.lean) and [Gains](../../lean/Conjectures/MajorityRegular/Gains.lean) use nine positions outside a second pivotal event to reduce its contribution. [Exceptions](../../lean/Conjectures/MajorityRegular/Exceptions.lean) counts the trials that may lack these positions. [Flux](../../lean/Conjectures/MajorityRegular/Flux.lean) and [Marks](../../lean/Conjectures/MajorityRegular/Marks.lean) sum the gains, average over the marks and complete the induction. This works even when two tests agree at some common trials and disagree at others.

For [degrees 79 through 82](REGULAR-79.md), the proof uses the consistency of actual colors shared between lists. [ListPrices](../../lean/Conjectures/MajorityRegular/ListPrices.lean) checks the shorter rows and [ListPlans](../../lean/Conjectures/MajorityRegular/ListPlans.lean) verifies sixteen plans for the last two rows in each pair of degrees. [ListTransfer](../../lean/Conjectures/MajorityRegular/ListTransfer.lean) combines estimates at zero, five and fourteen marks. [ListEvents](../../lean/Conjectures/MajorityRegular/ListEvents.lean), [ListFlux](../../lean/Conjectures/MajorityRegular/ListFlux.lean) and [ListInduction](../../lean/Conjectures/MajorityRegular/ListInduction.lean) bound the conflicting tests. [ListGraph](../../lean/Conjectures/MajorityRegular/ListGraph.lean) checks that each test uses actual list colors.

## The paired comparison at 77 and 78

The written [single-target estimate](REGULAR-77.md) and [paired estimate](REGULAR-PAIRED.md) have a second implementation in Lean with different rounding. Both use only the two common colors at each tested position. The third color may vary. [PairedTransfer](../../lean/Conjectures/MajorityRegular/PairedTransfer.lean) checks 25 plans for the six longest rows. The sum of the individual weights is $0.0013003$, below the allowance of $0.00131$. For two full rows the sets of 76 remaining positions coincide. [PairedPivots](../../lean/Conjectures/MajorityRegular/PairedPivots.lean) charges them together. At 77 active predecessors the cost of suppressing two labels is at most $1.049979228$, within the budget of $1.05$.

The written proof uses a single-label bound of $1.0263$ and a paired factor below $2.295$. [PairedPrices](../../lean/Conjectures/MajorityRegular/PairedPrices.lean) and the [formal profile bound](../../lean/Conjectures/MajorityRegular/ProfileBound.lean) allow $1.0264$ and $2.297$ respectively. The resulting pivotal cost is at most $0.000306512419$ per test, below $0.0003067$.

[ProfileData](../../lean/Conjectures/MajorityRegular/ProfileData.lean) stores the sparse boundary terms. [ProfileGrid](../../lean/Conjectures/MajorityRegular/ProfileGrid.lean) generates the interior coefficients. [ProfileRadix](../../lean/Conjectures/MajorityRegular/ProfileRadix.lean) proves uniqueness of the bounded base-$`2^{256}`$ encoding. [ProfileChecks](../../lean/Conjectures/MajorityRegular/ProfileChecks.lean) checks the 15 planes of total degree 62 through 76 separately in the kernel. This covers all 37,415 count profiles in those planes. The [Python cross-check](check_regular_77_lean.py) independently reconstructs the 28,636 interior coefficients and checks the boundary errors against [the supplied multipliers](regular-paired.txt). It is optional for Lean.

[ProfileSystem](../../lean/Conjectures/MajorityRegular/ProfileSystem.lean) connects the profiles to masked draws from the lists. [PairedInduction](../../lean/Conjectures/MajorityRegular/PairedInduction.lean) proves positive survival and the list theorem.

## Reproduction

Use the repository's [toolchain](../../lean/lean-toolchain) and [pinned dependencies](../../lean/lake-manifest.json). From the repository root, the first command builds this family alone. The second runs the repository's registered prebuilds, project axiom audit and kernel replay.

```sh
(cd lean && lake build Conjectures.MajorityRegular)
bash scripts/verify_lean.sh
```

The family has 46 modules. The [audit](../../lean/ProofAudit.lean) names 50 declarations from this family, including the expanded theorem, the integer certificate and the conditional reduction. No external computation is an axiom of these proofs.

## Checks on the contributor host

Lean 4.35.0 built all 46 modules with the repository default of one thread and 4,500 MiB. The registered prebuild also passed. An assembled version compiled with warnings treated as errors and passed a fresh kernel replay. All 50 named declarations used only axioms from `propext`, `Classical.choice` and `Quot.sound`. The project axiom audit at [68666520](https://github.com/Clear1nsight/solved-conjectures/commit/68666520bae6554f1ca34050be623e2cb34f0970) passed for 87,704 theorems. The repository-wide kernel replay was stopped before completion when research paused. Independent human review of the Q4 additions and hosted verification remain pending.
