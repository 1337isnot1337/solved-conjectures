# A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including 2-strong connectivity for a minimum-order counterexample and 3-strong connectivity at the first failing integer. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

## Source and sink components even without a spanning factor

For a minimum counterexample, the one-arc contraction lemma implies that every in-neighborhood contains a directed cycle. The proof in [Bang-Jensen, Wang and Wang, Lemmas 4.1–4.2](https://arxiv.org/html/2610.11517v1#S4) only uses # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d\ge k`$ for the loop conversion: a graph of order # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d`$ with minimum out-degree # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d`$ counting loops would have a loop at every vertex and at least # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

k`$ cycles. A larger looped minimum counterexample can have its looped rows completed, then have the loops deleted without dropping any of those rows below # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d`$. Hence the usual safe contraction applies even at # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d=2k-1`$. In particular this in-neighborhood conclusion applies to the given minimum counterexample: the contraction preserves every other vertex's original outgoing degree when the arc ends have no common predecessor, and keeps the contracted row at degree at least # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

d`$. Therefore arc ends have a common predecessor, and in-neighbors of any vertex have in-degree at least 1 within that in-neighborhood.

If # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

D[W]`$ is acyclic, every source component of # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

D-W`$ is cyclic. Otherwise an acyclic source component contains a vertex with no in-neighbor in its component. It has no in-neighbor in any other component, either, so its entire original in-neighborhood would lie in # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

W`$, a contradiction. If # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

|W|\lt d`$, every sink component is also cyclic, as its vertices retain positive out-degree inside that component. When both hypotheses hold and # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

W\ne\varnothing`$, there are at most # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

|W|`$ different components that are sources or sinks. If there is more than one component, choose a sink # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

A`$; each other terminal component contributes one cycle in the cut inequality. If there is just one component, the bound is immediate. 

**At the first failing integer, a minimum-order Bermond–Thomassen counterexample is 3-strong.** Suppose $`D-W`$ is not strong for a set $`W`$ of two vertices. By the digon reduction above, $`D[W]`$ is acyclic. Choose a sink component $`A`$ and a source component outside $`A`$. Such a source exists in any condensation with at least two vertices: within the complement of the sink choose a source, and the sink has no outgoing arcs to prevent it from remaining a source of the full condensation. That source component contains a directed cycle by the in-neighborhood argument. On the other hand, all vertices of $`A`$ lose at most two outgoing neighbors to $`W`$ and none to other components. Hence $`D[A]`$ has minimum out-degree at least $`d-2=2(k-1)-1`$ and has $`k-1`$ disjoint cycles by the choice of $`k`$. These cycles and the source cycle give $`k`$ disjoint cycles in $`D`$, a contradiction. Together with the one-cut result this proves 3-strong connectivity. The same proof shows that any acyclic separator leaving at least two components forces every sink component to contain a vertex with at least three out-neighbors in the separator, since otherwise that sink retains the threshold for $`k-1`$.

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

k`$, a two-vertex set # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

W`$ is acyclic and # A deletion budget for minimum cycle-packing counterexamples

**Status:** completed structural reduction, including the absence of strong cut vertices in a smallest Bermond–Thomassen counterexample. The full conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Fix $`d\ge k\ge1`$ and let $`D`$ be a smallest-order finite simple loopless digraph with minimum out-degree at least $`d`$ and fewer than $`k`$ vertex-disjoint directed cycles. Let $`\nu(J)`$ denote the maximum cycle-packing size in a digraph $`J`$.

## Paying for degree restoration with cycles in the deleted set

Take a nonempty set $`C`$ and write $`U=V(D)\setminus C`$, with $`|U|\ge d+1`$. For $`v\in U`$ let $`\ell(v)=\max(0,d-d^+_{D[U]}(v))`$. Call $`G\subseteq U`$ feasible if each $`v\in U\setminus G`$ has at least $`\ell(v)`$ distinct vertices in $`G`$ to which it has no outgoing arc. Here $`G`$ can contain deficient or nondeficient vertices. For tails in $`G`$ itself there is no constraint.

**Theorem.** Every feasible $`G`$ satisfies $`\nu(D[C])\lt |G|`$. In particular, writing $`P(C)`$ for the exterior predecessors of $`C`$, one has $`\nu(D[C])\lt |P(C)|`$.

**Proof.** For each tail outside $`G`$, add exactly its deficit in missing arcs to $`G`$. For every tail in $`G`$, add exactly its deficit in arbitrary missing arcs within $`U`$, avoiding a loop; there is room since $`|U|-1\ge d`$. Every artificial arc is incident with a vertex of $`G`$. The repaired digraph on $`U`$ is smaller and has minimum out-degree at least $`d`$, so it has $`k`$ disjoint cycles. At most $`|G|`$ of them use an artificial arc. The remaining cycles use only original arcs and avoid $`C`$. If $`|G|\le\nu(D[C])`$, use the requisite number of cycles in $`C`$ to replace all discarded cycles. This contradicts the choice of $`D`$. Finally $`G=P(C)`$ is feasible because every vertex outside it has deficit zero. □

Equivalently, among *all* degree-restoring additions on $`U`$, the minimum size of a vertex set incident with every added arc equals the minimum size of a feasible $`G`$. Necessity follows by looking at any deficient tail outside the vertex set; sufficiency is the explicit repair. This interpretation does not identify a minimum repair set efficiently.

## Strong cuts and the factor obstruction

Let $`V(D)=A\mathbin{\dot\cup}W\mathbin{\dot\cup}C`$ with $`A,C\ne\varnothing`$ and no arc from $`A`$ into $`C`$. Since any vertex of $`A`$ retains its full out-degree in $`A\cup W`$, this latter set has size at least $`d+1`$. The exterior predecessors of $`C`$ all lie in $`W`$. Therefore
```math
\nu(D[C])\lt |P(C)|\le |W|.
```
The same argument applies to any nonempty proper out-closed set $`A`$ in $`D-W`$ and its complement $`C`$ in that digraph.

**Corollary.** A smallest counterexample is 2-strong. More generally, if deleting a nonempty $`W`$ leaves a digraph with a spanning cycle factor, it has at most $`|W|`$ strongly connected components.

The digraph $`D`$ is strong, since a sink strongly connected component of a nonstrong $`D`$ would be a smaller counterexample. For the component bound, the claim is immediate when there is one component or no vertices. Otherwise take a sink component $`A`$ of $`D-W`$. Each other component contributes a different cycle of the factor to $`C`$, since a directed cycle cannot cross strongly connected components. The displayed bound yields at most $`|W|-1`$ other components. In particular, the preceding [cycle-factor resilience theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53830cddb20a982c2b8c140d4176f7ca223ccd61/results/bermond-thomassen-digons/CYCLE-FACTOR-ROBUSTNESS.md) supplies a factor after any single deletion. Thus no strong cut vertex exists.

Consequently two prescribed arcs with distinct tails and heads in a smallest counterexample can fail to extend to a spanning factor **only** through an induced sink cut of surplus 1. Indeed, the [pinning theorem](https://github.com/1337isnot1337/solved-conjectures/pull/2129) has margin $`\min(\eta,\kappa)`$, where $`\eta\ge1`$ by the sink certificate and $`\kappa\ge2`$ by the corollary. A two-arc failure requires margin 1 and cannot be the strong-cut case. This still does not bound the number of cycles in the factor.

## An additional test for the exact threshold

If $`k`$ is the first failing integer at $`d=2k-1`$, the minimum counterexample has no digon. Deleting a digon leaves minimum out-degree at least $`2k-3=2(k-1)-1`$ and therefore $`k-1`$ disjoint cycles, to which the digon can be added. For a directed cycle with nonempty complement, the same first-failing argument excludes it whenever each remaining vertex has deficit at most two. In particular, every directed triangle in the minimum counterexample has a common exterior predecessor of out-degree exactly $`d`$: failing that, no remaining vertex has deficit more than two. This last observation uses the first-failing-$`k`$ hypothesis, not the repair theorem.

2\lt d`$. Thus a strong two-cut leaves a condensation with exactly one source and one sink, which are distinct, even when a spanning factor is absent. This does not exclude internal condensation components.

## Attribution and audit

The minimum-order contraction method is classical; see the original [Bermond–Thomassen survey](https://doi.org/10.1002/jgt.3190050102), and the account of Thomassen and Alon's contractions in [Bang-Jensen, Wang and Wang, §4](https://arxiv.org/html/2610.11517v1#S4). The asymptotic bound there does not settle the exact threshold. The repaired cycles here are **discarded and replaced**, not lifted along original paths; nothing requires the artificial arcs to represent paths in the removed part. A focused source search on cut vertices, minimum counterexamples and out-degree restoration did not establish priority. Direct audit checked loop avoidance, per-tail addition capacity, preservation of disjointness outside the discarded cycles, and the sink-component choice. No independent review.
