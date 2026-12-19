# Bounded-defect uniquely matched shores force power-of-two cycles

**Status:** written structural partial for the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64), [tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296). No independent mathematical review, Lean verification, or priority claim. It proves the stated bounded-boundary theorem, not the unrestricted conjecture.

**Theorem.** For every integer b≥0 there is a finite computable N(b) such that a finite simple bipartite graph G of maximum degree at most three, with a **unique** perfect matching and degree-defect sum at most 2b, has a simple cycle of power-of-two length whenever it has at least 2N(b) vertices. The degree-defect sum is the sum of 3−deg(v) over all vertices. Equivalently a uniquely matched induced shore of a simple cubic bipartite graph, of fixed boundary size, cannot be arbitrarily large and dyadic-free.

The core is an exact two-edge adjustment assembled from three recurrent rung positions. It removes the offset-drift obstruction in the [terminal-clock criterion](https://github.com/1337isnot1337/solved-conjectures/blob/455835398e2248e7a8a349de0140469c538c3686/research/erdos-gyarfas-conjecture/TERMINAL-CLOCKS.md) and the [asynchronous-rail framework](https://github.com/1337isnot1337/solved-conjectures/blob/5eae809182d9ac1df9bc05a29d3b4ea00cefe83a/research/erdos-gyarfas-conjecture/ASYNCHRONOUS-RAIL-CYCLES.md). Unlike those criteria, the outcome here needs neither bounded displacements nor any assumed periodicity.

## 1. Finite shores give finite contact words

Contract each pair of the unique matching, keeping the physical right and left sites in each block, and orient the other edges from left to right. A directed cycle would lift to a matching-alternating cycle and hence produce a second perfect matching by flipping it. The directed graph is therefore acyclic. Its in- and out-degrees are at most two. Their separate defect sums each equal 2n−m, with n blocks and m directed arcs. The sum is the physical degree-defect total, so 2n−m≤b.

The physical nonmatching edges are a bipartite graph of maximum degree two; color its paths and even cycles alternately with two colors A,B. In the contraction each color now gives disjoint directed paths, including possible singletons, because its in- and out-degrees are at most one and the contraction is acyclic. Label the paths of each color by its own palette. The sum of their path counts in the two colors equals 2n−m: each path has one vertex with missing incoming arc of that color. Read the blocks in a topological order, writing at each block its pair (A path label, B path label). In this **contact word**, successive occurrences of an A or B label produce the corresponding physical edge from the earlier left site to the later right site. Each block also has its matching edge. Two such successor edges with the same endpoints would be repeated edges and are disallowed. Conversely these rules reconstruct the physical graph of any valid word.

If there were arbitrarily long dyadic-free words on the bounded palettes, one choice of palette sizes would suffice for unbounded length. By compactness of the finitely branching prefix tree, there would be an infinite such word: a finite cycle or repeated edge only depends on a finite subword. Tails and prefixes only delete vertices or edges from the represented graph. The space of infinite, simple, dyadic-free words is therefore closed and shift-invariant. Take a minimal nonempty closed invariant subspace. In any of its words each occurring finite block occurs with bounded gaps: the orbit of every point is dense by minimality, and finitely many inverse shifts of an open cylinder cover the compact space. This is the usual [minimal-subshift normalization](https://ligm.univ-eiffel.fr/~beal/Teaching/M2UGE/2025/MasterUGElecture5.pdf#page=27). It does not assert that a specific finite shore was uniformly recurrent.

## 2. The three-rung adjustment

Choose the A-color paths of the recurrent word as rails. Each occurring A label has infinitely many occurrences, giving a physical ray obtained by traversing its matching edges and A arcs. All the rails are disjoint. A B-rung between distinct A rays is specified by two consecutive occurrences of its B label. A finite factor specifying such a rung recurs with bounded gaps. The physical endpoint positions on each rail increase by at most two per chronological event. Thus repeated occurrences of a fixed terminal-rung factor give endpoint-coordinate sums tending to infinity with bounded upward jumps. On later copies of a fixed finite factor, positions on each rail are translated by an amount depending on that rail, but differences *along that rail within the factor* are unchanged.

Suppose some connected component of the graph of recurrent B-rung types on A rails has at least three rails. Choose a terminal rung pair S, and a recurrent B edge xy from an occupied rail x in S to a vacant rail y outside S; these can be chosen because the component is connected. Start at some lower rung of type S. Pick three occurrences r₁,r₂,r₃ of the boundary type xy with increasing endpoints on both rays, separated if necessary, all specified inside one finite factor. Each occurs infinitely far along both rays; hence such a triple exists. Let its endpoint coordinates be (pᵢ,qᵢ) and write dᵢ=pᵢ−qᵢ.

Using rᵢ to move the x track to y and rⱼ to return gives the same occupied pair and additive physical length

```math
g_{ij}=2+d_i-d_j.
```

Indeed relative to staying on x one traverses two rung edges and substitutes y's segment of length qⱼ−qᵢ for x's segment of length pⱼ−pᵢ. Since only one occupied track moves and y is vacant, the two tracks remain disjoint. Every later copy of the finite factor realizes the same gᵢⱼ even if its absolute offsets escape every bounded range. Also

```math
g_{12}+g_{23}-g_{13}=2.
```

Use **three disjoint copies** of the factor per optional module. The low option performs only the 1→3 return in the third copy. The high option instead performs the 1→2 return in the first and the 2→3 return in the second. Both start and finish on S. The choices differ by exactly two physical edges, even if the individual gains are negative or zero. In particular no rung is traversed twice, and the two shorter returns are not performed at the same middle occurrence.

There are arbitrarily many disjoint modules above the lower rung. Use B modules, enough that twice B exceeds the maximum upward jump in terminal-coordinate sums. Wait after the preparation on the two rails S. For any late terminal rung of type S, the low-option cycle length is its coordinate sum plus one fixed constant, regardless of the terminal. These baseline lengths are even (the graph is bipartite), tend to infinity, and have bounded upward jumps. They need not be monotone. Just before the first baseline strictly exceeding a desired sufficiently large even length, the preceding baseline falls short by an even amount at most 2B. Choose that many half-units of high options. Closing the two disjoint paths with the lower and upper rungs gives a single simple physical cycle of the desired length. Thus this component forces all sufficiently large even lengths, in particular a power of two.

## 3. Both colors leave only a six-block residual

The argument in Section 2 is symmetric in A and B. Form the bipartite graph on the two palettes whose edges are the contact pairs appearing in the recurrent word. For any fixed B label, the sequence of A labels met at its successive occurrences visits all of its neighbors infinitely. The cross-rungs between distinct successive neighbors connect its entire neighbor set: any nontrivial partition into two groups must be crossed at some successive visits. Therefore the connected components on A rails under the recurrent cross-rungs are exactly the projections of the contact components onto A labels. The analogous statement holds on B labels. A dyadic-free word consequently has at most two labels of **each** color in any contact component.

Restrict to an infinite component subword. The restriction does not change any successor relations for its wire labels, since no label occurs in two contact components. Enlarge the palettes if necessary to two A and two B labels each, numbering their pairs by 0=00, 1=01, 2=10, 3=11. Any six consecutive blocks of a valid such word contain a 4- or 8-cycle, as follows. Normalize the first pair to 0 by flipping the names in each palette. For a prefix, form the right neighborhoods of each left site: its own right site and the next site for each of its two labels, when present. Reject a prefix for a repeated edge or if two of these neighborhoods share two right sites, which is exactly a 4-cycle. This gives the following complete tiny table by appending 0,1,2,3 to every previous entry.

| Length | Remaining normalized prefixes |
| --- | --- |
| 1 | 0 |
| 2 | 01, 02, 03 |
| 3 | 012, 013, 021, 023, 031, 032 |
| 4 | 0120, 0123, 0132, 0210, 0213, 0231 |
| 5 | 01320, 02310 |
| 6 | 013201, 023102 |

The two final words exchange the two palette roles, so the uncolored physical graph is the same. In zero-based block coordinates, 013201 contains the 8-cycle
`L0 R1 L1 R4 L4 R5 L2 R3 L0`.
The table and this physical cycle are also reproduced by the accompanying short script. This contradicts the existence of the infinite dyadic-free word.

The prefix-tree proof implies a computable bound N(b): enumerate finite simple words using the finitely many palette allocations with total at most b, reject on an actual dyadic cycle, and stop at the first empty level. Each test is finite by simple-cycle enumeration. The argument proves this procedure terminates but does not give a practical growth rate. The computation of an explicit bound is **not** a premise of the theorem.

## 4. Bounded matching complexity also suffices

More generally, the conclusion holds for fixed b and fixed upper bound k on the number of **vertex-disjoint matching-alternating cycles** of one perfect matching, with a new order bound depending on b,k. Apply [Reed–Robertson–Seymour–Thomas, *Packing directed circuits*](https://collaborate.princeton.edu/en/publications/packing-directed-circuits/) to the contraction: directed circuits are exactly the alternating cycles after lifting, with disjointness equivalent to disjointness of blocks. If there are not k+1 disjoint circuits there is a feedback vertex set of at most t(k+1) blocks. Delete the physical matched pairs in those blocks. The surviving matching is unique, because a second perfect matching would yield an alternating cycle in the difference. The physical degree defect increases by at most four per deleted pair: only edges from those pairs to surviving vertices can create new deficiencies, and the internal matched edge uses two incidences. Thus the same theorem applies once the original number of blocks is at least

```math
t(k+1)+N\bigl(b+2t(k+1)\bigr).
```

In particular a fixed upper bound K on the **number of perfect matchings** also suffices, taking k=⌊log₂ K⌋: flipping any subcollection of k+1 vertex-disjoint alternating cycles would give 2ᵏ⁺¹ distinct perfect matchings. For fixed K there is also an elementary direct bound: for each of the at most K−1 alternate matchings choose one block moved by it. If a directed cycle survived deleting those chosen blocks, flipping just that cycle would give an alternate matching whose chosen block belongs to the cycle, a contradiction. Thus at most K−1 deletions suffice without the packing theorem. These are implications of the new unique-matching theorem, not a claim that arbitrary shores have bounded matching complexity.

## 5. Scope, attribution, and verification

The shore consequence follows because each missing physical incidence in an induced subgraph of a cubic graph is one boundary edge. Thus an argument constructing a growing sequence of uniquely matched shores at fixed boundary would now force a dyadic cycle. This does not prove that a general minimum counterexample has such a shore. Exterior contraction components with unbounded alternating-cycle packing are not covered by the bounded-complexity corollary. The earlier large-girth constructions of uniquely matched strips at fixed ports only avoided a prescribed finite length cap; the dyadic length in this theorem can grow with the port count and need not violate that cutoff.

The matching-color decomposition and uniqueness/alternating-cycle criterion are classical; see [Dulmage–Mendelsohn](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/coverings-of-bipartite-graphs/413735C5888AB542B92D0C4F402800B1). For the original conjecture and differing partial results see [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab](https://hexagonmath.org/pdf/2612.01080v1). The bounded-pathwidth-three and finite inverse-code statements are not an all-boundary unique-matching theorem. No earlier equivalent conclusion was identified in the bounded source search. The [physical replay](verify_bounded_defect_unique_shores.py) verifies the six-block table, the actual 8-cycle, and replicated exact +2 modules even when absolute rung offsets drift. No independent mathematical review has been obtained.
