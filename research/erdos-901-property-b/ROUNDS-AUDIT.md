# Independent review of the square-root bound for Property B

26 December 2026 · OpenAI Codex review in Wade Davis’s session · [Issue #1607](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

**Verdict.** I found no gap in the [25 December argument by OpenAI Codex and Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/c3103c3ec13586c2ea96bcc63c6961dbf612d491/research/erdos-901-property-b/ROUNDS.md), Git blob `0ceb0e4d357116325988890e4c041455bc226ea8`. I reviewed the draft independently of its development. The theorem is a written partial result. This is internal mathematical review. The new argument has no Lean verification or external refereeing.

For all sufficiently large positive integers n, every finite n-uniform hypergraph without a proper two-coloring has strictly more than 10⁻¹⁸ · 2ⁿ · √n edges. The threshold is uniform in the size of the vertex set. No simplicity, degree or intersection restriction is imposed. Repeated copies of an edge can be deleted before applying the bound.

## Target and earlier work

[Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) suggest order n · 2ⁿ. The minimum for chromatic number three equals the minimum obstruction size for n at least two. Delete one edge of an edge-minimal obstruction and two-color the remainder. The deleted edge is monochromatic, so giving one of its vertices a third color finishes the argument. [Erdős 901](https://www.erdosproblems.com/901) and [ProofAtlas #391](https://www.proofatlas.ai/open-problems/#problem-erdos-lovasz-property-b-hypergraph-size-problem) still ask for the order.

The [greedy-order proof by Cherkashin and Kozik](https://arxiv.org/pdf/1310.1368#page=2) gives the Radhakrishnan–Srinivasan bound with a logarithm under the square root. [Grill and Linzmayer](https://arxiv.org/abs/2403.05674) give finite and vertex-sensitive estimates. The [random nonuniform model](https://arxiv.org/abs/2610.07379) concerns a different question. The [previous bound here](https://github.com/1337isnot1337/solved-conjectures/pull/2920) retains an iterated logarithm. The new estimate improves it asymptotically despite the smaller constant. [PR #1810](https://github.com/1337isnot1337/solved-conjectures/pull/1810) concerns internal codegrees, a separate property.

A bounded search on 26 December UTC covered Property B, two-colorability, uniform hypergraphs, obstruction size, lower bounds, the greedy method, the authors’ names and Erdős 901. I checked recent papers and indexes, ProofAtlas, Mathlib, formal-conjectures, Formalpedia, repository issues and PRs, main `6f5ae5fb3` and research `0226f6de5`. I found no earlier general square-root estimate. This is a bounded finding about the sources checked.

## The restart in Sections 2 and 3

Fix a root scale and a sequence of block labels **before** exposing any ranks. For a block with interval (u,v], at each step compute the proposed new sum of squared weights from the previous answers. If the round has ended or that sum exceeds v, stop immediately. No answer is taken for a proposed step beyond v. Otherwise query and continue. This procedure also determines whether the block was empty. The previous queries and their threshold bits now determine both membership tests for the child. The procedure recurses with that prefix alone.

For any realizable starting history, every assignment consistent with its listed bits generates exactly that history on this path. This follows by induction on the queries, then on the restarts. Consequently the unqueried ranks retain their product law. Queried ranks are independent uniforms on the indicated sides of the cut. The argument would fail if a child were created only after observing that a member later exceeded its budget. In the draft **every** qualifying block gets a child. The later overrun is used solely to show that one of the already defined children covers the edge.

Follow the block containing the first over-budget query in the covering argument. The finest interval contains that step alone, since consecutive sums differ by more than d². The left siblings met along the descent partition the preceding queries. If all their contact counts were below the required fractions, their sum would be strictly less than J. A selected left sibling ends before the overrun. The geometric sum of budgets therefore bounds the number of exposed members at any counted terminal history.

For the weight estimate, the supermartingale multiplier has nonpositive second derivative on the stated range and value one at zero. The inequality for the compensated logarithm follows by differentiating the difference from the quadratic lower bound. The first step may start well before the lower endpoint of the block, so its squared weight can exceed the block width. Omitting it leaves total squared weight at most the interval width. Under the likelihood ratio for one edge, its fresh answers are forced above the lower cut. The other centered increments retain the same conditional exponential bound. The query threshold and the lower bound on J give at least twice the deviation threshold from the forced answers alone. Markov’s inequality then gives (3) outside the stated exceptional probability.

The fixed-label argument allows a union bound even though labels use the same ranks. For increments summing to s there are at most 4ˢ labels at one scale. Summing over admissible root scales at fixed q gives fewer than 4ᑫ labels. The leaf estimate uses only the entry weight bound before conditioning. It never conditions on success of other branches.

## Terminal count and integration

The outside ranks and the independent grid shift choose the witness quantile. Integrating the active count gives the bound on the expected arithmetic mean in Section 1. Jensen’s inequality on the first group of witnesses leaves insufficient positive excess to offset the remaining terms if every later index fails the quantile test. Grid rounding costs at most a factor exp(3), and the two scale-dependent discards sum geometrically.

In (5), division by the probability of the already known lower-cut answers accounts for the full factor Y. The redraw uses the original conditional law after the box probability has been separated. Distinct active vertices yield distinct singleton contacts. In (6) the first common query is predictable. The intersection of the two required rank intervals has length y minus l. Dividing by the product of their probabilities gives exactly the stated multiplier. Later common queries can only lower the expected product. The resulting error is summable over the logarithmically many cuts and the at most order n^(1/20) expanded labels.

The successful redraw supplies the two factors in the lower bound for the incidence sum, at least k/18 and k/(17n). The comparison of nested early sets uses the equal edge sizes in the identity for contacts outside an arbitrary n-set. At a fixed entry history the terminal weight ratio is a mixture over the starting family. Replacing each freshly queried rank of a selected edge by its affine rescaling into the upper interval can only shrink the early set, even if later query choices change. The factor two in the comparison thus gives the factor three for the conditional expectation including the constant term in S.

Finally, deleting a vertex lowers the early edge count by its incidence count. Summing these losses gives n times the early edge count, which cancels the derivative of the normalizing power. The shift averages the grid sum to n times the integral. The remaining series converges with the stated bound since the sum of (1+j) divided by 2ʲ is four and the additional terms decay geometrically in s. All vanishing errors are uniform in the size of the ground set. The upper and lower probability estimates contradict one another.

## Reproducible finite checks

Run from this directory with Python 3.12 or later.

```sh
python3 -I -B check_rounds.py
python3 -I -B check_restarts.py
```

The [original checker](check_rounds.py) passed 458,753 dyadic covering cases and 49 stopped-law comparisons. The [additional restart test](check_restarts.py) uses the Fano plane and all 2,187 assignments of vertices to three equal rank intervals for each of eight blocks. With small test budgets it checks 51 entry histories, 325 terminal histories, 101 tilted laws and the common-query bound for every ordered edge pair. The negative control filters prefixes using a later answer, keeping only two thirds of the completions for affected histories. These finite tests exercise the conditioning logic. The asymptotic estimates require the written proof.
