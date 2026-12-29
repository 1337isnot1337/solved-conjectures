# A deletion budget for minimum cycle-packing counterexamples

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status:** completed structural reduction, including 2-strong connectivity for a smallest counterexample and 3-strong connectivity at the first failing integer. Direct written self-audit; no independent review, formalization, or priority claim.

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

## In-neighborhoods and terminal components

The classical safe contraction applies at each floor $`d\ge k`$ used here. Allowing loops in the smaller graph is harmless: at order at least $`d+1`$, add one missing nonloop arc to each looped row that needs it, then delete the loops. If the resulting graph has $`k`$ disjoint cycles, replace each cycle meeting an originally looped vertex by a loop at one such vertex. The other cycles use original arcs. At order $`d`$ the floor forces a loop at every vertex, giving $`k`$ cycles already; smaller orders cannot meet the floor.

For an arc $`u\to v`$ with no common predecessor, merge its ends, keeping the outgoing row of $`v`$ and redirecting incoming arcs from exterior vertices to either end. No exterior row loses degree, since none points to both ends. An arc $`v\to u`$ becomes a loop. A nonloop cycle through the merged vertex lifts by using $`u\to v`$ if it entered at $`u`$, and a loop there lifts to the original digon. Thus all cycles in a packing lift, contradicting minimality. So every arc has a common predecessor, and each in-neighborhood induces minimum in-degree at least one.

If $`D[W]`$ is acyclic, every source component of $`D-W`$ is cyclic: a singleton source would have its original in-neighborhood in $`W`$. If also $`|W|\lt d`$, every sink component retains positive out-degree and is cyclic. Choose a sink component as $`A`$ in a nonstrong condensation. Each other source or sink contributes one disjoint cycle to $`C`$, so there are at most $`|W|`$ distinct terminal components. The argument does not count internal components.

## Half the separator budget at the first failing integer

Now take $`d=2k-1`$ at the first failing integer. In the displayed separation with $`s=|W|\ge1`$, write $`t=\lceil s/2\rceil`$. Then $`\nu(D[C])\lt t`$. For $`t\ge k`$ this follows from $`\nu(D)\lt k`$. Otherwise the out-degree in $`D[A]`$ is at least $`d-s\ge 2(k-t)-1`$, which supplies $`k-t`$ cycles by first failure. Another $`t`$ cycles in $`C`$ would contradict the choice of $`D`$.

One can absorb $`J\subseteq W`$ into $`A`$: if $`t'\ge1`$, $`|W\setminus J|\le2t'`$, and every vertex of $`J`$ has at least $`d-2t'`$ out-neighbors in $`A\cup J`$, then $`\nu(D[C])\lt t'`$. For $`t'\lt k`$, vertices of $`A`$ lose at most $`|W\setminus J|`$ outgoing arcs, so the same proof applies to $`A\cup J`$. For $`t'\ge k`$ the bound is automatic.

The factor-based component bound and the acyclic-separator terminal-component bound consequently improve to $`\lceil |W|/2\rceil`$ in a nonstrong condensation under their respective hypotheses. If a strong cut had size at most two, it would induce an acyclic graph since $`D`$ is oriented. A source distinct from a chosen sink component then supplies a cycle in $`C`$, contradicting $`\nu(D[C])\lt1`$. Hence $`D`$ is 3-strong.

## Attribution and audit

The minimum-order contraction method is classical; see the original [Bermond–Thomassen survey](https://doi.org/10.1002/jgt.3190050102), and the account of Thomassen and Alon's contractions in [Bang-Jensen, Wang and Wang, §4](https://arxiv.org/html/2610.11517v1#S4). The asymptotic bound there does not settle the exact threshold. The repaired cycles here are **discarded and replaced**, not lifted along original paths; nothing requires the artificial arcs to represent paths in the removed part. A focused source search on cut vertices, minimum counterexamples and out-degree restoration did not establish priority. Direct audit checked loop avoidance, per-tail addition capacity, preservation of disjointness outside the discarded cycles, and the sink-component choice. No independent review.
