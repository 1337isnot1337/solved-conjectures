# Core balancing with nonuniform return eligibility

**Scope.** Conditional theorem in the balanced complete-interface slot model for Chvátal’s toughness conjecture. Not a resolution of the general conjecture. Self-audited; no independent review or priority claim.

Let M be a reference quota assignment. Let C be a nonempty core with a reserved set P admitting two core assignments with the quotas of M on P and connected disagreement on C. Reserve another disjoint set Q of slots owned in C under M. These are the repair slots: in each color they may keep their owner or move to any eligible core label. Put L equal to the number of outside labels, assumed positive, and exclude P and Q from the routing. Let a(I) count the remaining gates owned outside I that see an outside label in I. Let c(v) count the remaining gates owned by outside label v that see **at least one** core label. Choose r distinct outside targets Y with direct source gates from C, using any gate at most twice. Assume

```text
2 a(I) ≥ |I ∪ Y|                         (nonempty outside families I)
2 c(v) > L − r + indicator(v in Y)       (each outside label v).
```

For any core family S write b(S) for the number of Q-gates owned in S that see a core label outside S. If b(S)≥ceil(L/2) for every nonempty proper S ⊂ C, there are two quota assignments with connected disagreement. In fact one can replace this uniform bound by the exact color-specific tests below.

## Proof and audit

Contract C to H only for routing, preserving the original owner of every source gate. No routing arc enters H. Use capacity two per remaining gate, with allowed heads the eligible outside labels other than its owner. Predebit the r direct paths. For a receiving cut I the residual doubled capacity is at least 2a(I)−r, against demand |I|−|I intersect Y|. To see sufficiency, optimize placement of gate vertices for any fixed receiving family: an entering gate can contribute at most its capacity, and it contributes its full residual capacity unless a destination arc crosses instead; those destination arcs may be given arbitrarily high capacity. This is the integral max-flow cut criterion. Remove directed cycles and retain the chosen direct paths: they start at H and cannot lie on any cycle. Decompose into L simple paths terminating once at each outside label. The number A(v) of transit uses of v-owned gates is at most L−r−1+indicator(v in Y), because no fixed direct path transits v and its own terminal path never transits it. Choose a return-capable v-owned gate of use ≤1, preferring unused; one exists because 2c(v)>A(v). Add one return from v via that gate to H. This is a circulation.

Before splitting, insert an intermediate vertex just after H on all departures: a common arc H→H' has exactly L units, and every source gate is reached from H'. Integer circulation rounding with floor/ceiling bounds around half the circulation gives two balanced colors; the original fractional half lies within all bounds. On each physical gate the owner-to-gate arc enforces at most one move per color, and on H→H' the colors have at most ceil(L/2) moves each. The complement of the rounded solution gives the second color within the same bounds. All outside quotas balance already. Core balance in each color is the only issue left.

For one color let d(u) count departed units from actual core owner u. Each return token j needs a core destination in its nonempty eligible set E(j) ⊆ C. The exact criterion for extending these fixed moves via Q is
```text
#{j : E(j) ⊆ S} ≤ sum_{u in S} d(u) + b(S)       (all S ⊆ C).
```
Necessity: every return confined to S must either settle one departure demand there or supply a unit leaving S through a Q-gate. Sufficiency: put capacity 1 from a source into each return token, high-capacity arcs from it to E(j), capacity 1 from each Q owner into its gate vertex, high-capacity arcs from there to eligible core destinations other than its owner, and capacity d(u) from each u into a sink. For a cut whose source side contains the core family S, the optimal placement brings onto the source side exactly the tokens confined to S, and places each Q-gate vertex to minimize its cut capacity (one for each gate counted by b(S)). Hence the minimum capacity for that S is total returns minus confined returns plus d(S)+b(S). The inequalities, including equality of total counts at C, give a saturating integral flow, which supplies eligible return heads and at most one move per repair gate. Each color may use the same Q-gates independently. The uniform bound suffices because each color has at most ceil(L/2) total tokens. Nothing requires a token to return to the owner of the particular path that delivered it.

Apply the two P assignments. They connect C and do not disturb the balanced quotas. If any component I of disagreement is disjoint from C, choose v last in a topological order of the acyclic outside routing restricted to I. All routing moves from v go outside I. A return gate unused in routing would disagree between v and C. Thus none of the c(v) gates is unused by routing, and the chosen return shares its gate with exactly one routing use. Since both heads of the shared gate may be outside I, do not count it as an edge incident to v. Every other one of the c(v) gates must have two routing uses (a single use would disagree between v and a label outside I). Hence A(v)≥2c(v)−1, contradicting A(v)≤L−r−1+indicator(v in Y) and the strict hypothesis. In particular, on the shared gate the two heads are both outside I, so that gate by itself need not connect v; counting the other gates is essential.

## Family at full outside width with no all-core returns

For any t≥1 use C={a,b}, L=2t, and P made of 2t pair slots seeing a,b, t initially owned by each. Swapping one each in just one color connects C. Take Q to consist of t pair slots owned by a and t pair slots owned by b. Take t source gates owned by b, each seeing b and every outside label, and t return gates at each outside v, each seeing exactly v and a. Then b(S)=t on the two proper nonempty core cuts, a(I)=t for each nonempty outside family, and all L deliveries may be direct, two per gate. No return can reach its actual departure owner b; repair transfers each return from a to b. No universal label exists. The model also meets every t-Hall-reserve cut: if the family splits the core, P supplies t incoming gates; if it contains C, an omitted outside label contributes t gates; if it contains only outside labels, b’s source gates supply t. This family is illustrative; the exact cut theorem is not restricted by the example.

## Attribution and status

This extends the repository’s earlier connected-core fans theorem (PR #2413) and its research appendix (0d290b57ff1716719dc61b817320d5ab181d61d6), neither of which uses a repair reserve for nonuniform returns. Integral max-flow and circulation are classical (e.g., [Hoffman](https://doi.org/10.1090/psapm/010/0114759)); no novelty claim for the cut argument itself. [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039) state the unrestricted problem as open; [Christoph–Hunter–Sudakov](https://arxiv.org/abs/2609.30165) obtain almost spanning cycles at polylogarithmic toughness, and [Shan](https://arxiv.org/abs/2611.12519) treats dense almost regular graphs. None of those conclusions gives a general connected-core witness or resolves the unrestricted conjecture.

Replay: `node check_core_repair.js`. It compares the exact cut test to enumerating concrete repairs and checks explicit full-width instances; it does not prove existence of a usable core in arbitrary tough graphs.

## Exact test before choosing a split

The fixed-color inequality is useful when the two colors have already been prescribed, but it is unnecessarily strong when their split is free. Instead stop after adding the return tokens, before splitting the doubled routing. Let D(u) count **all** departures of actual core owner u, and let T be the multiset of return tokens. For each family S of core labels the exact condition is now

```text
#{j in T : E(j) ⊆ S} ≤ sum_{u in S} D(u) + 2 b(S).
```

To prove necessity, add the fixed-color inequalities for any successful pair of colors. For sufficiency use the same repair network with demand D and double only the owner-to-Q-gate capacities; every token still supplies one integral unit. Run max flow, restore the actual core owners of the source gates, redirect each selected return to its computed actual core destination, and add the Q movements from the repair. This is a single balanced circulation on all actual labels: flow balance in the repair network equates each core label’s net incoming repaired flow to its number of outside departures. All physical gates carry at most two moves in aggregate, including those shared by routing and returns. Now round half the circulation integrally **after** restoring the actual owners, retaining a complementary color. Each color respects every actual quota and moves each physical slot at most once. The same last-vertex argument depends only on which gates have total use one or two and on the underlying acyclic outside routing, not on the colors of those moves. Attach P as before.

Thus aggregate feasibility is exact for this fixed doubled routing and fixed choice of return gates, with the split free. This does not characterize the existence of a routing or a choice of return gates that satisfies the aggregate inequalities. For instance, with two departure units from b, both returns confined to a, and one a-to-b repair gate, the aggregate test holds. A prescribed split sending both departures and both returns in one color fails; splitting after repair puts one unit through the repair gate in each color.

The replay also compares the doubled-capacity test against exhaustive enumeration, duplicating each Q-gate as two independently usable copies in the brute-force check only.
