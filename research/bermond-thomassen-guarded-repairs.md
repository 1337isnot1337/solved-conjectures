# Guarded repairs with protected replacement cycles

**Status:** completed joint suppression-and-replacement criterion for hypothetical minimum counterexamples. Direct written self-audit; no independent review, formalization, priority claim, or general resolution.

Let $`D`$ be a minimum-order counterexample at minimum out-degree $`d\ge k\ge 1`$. Delete a nonempty proper set $`S`$ and choose $`t`$ disjoint protected cycles inside it. Add missing arcs, temporarily allowing loops, to make the reduced digraph $`J`$ on $`U=V(D)\setminus S`$ have minimum out-degree at least $`d`$. Each added arc is either routed along a fixed original path through $`S`$ avoiding all protected cycles, or is arbitrary and not to be lifted. For a loop, the route is a simple directed cycle based at its retained vertex, with other vertices in $`S`$.

A guard set $`G\subseteq U`$ meets an artificial arc if it contains either endpoint. Suppose $`|G|\le t`$ and the following hold:

1. Every arbitrary added arc meets $`G`$.
2. For every pair of routed arcs whose paths share an interior vertex, if the pair can occur on two distinct vertex-disjoint cycles of $`J`$, then at least one of those two arcs meets $`G`$.

**Theorem.** No such construction exists in a minimum-order counterexample.

Indeed, $`J`$ has a packing of at least $`k`$ cycles by minimal order and the classical loop conversion. Discard every cycle using an artificial arc that meets $`G`$; each such cycle contains at least one different vertex of $`G`$, so at most $`t`$ cycles are discarded. All remaining artificial arcs are routed. No two different retained cycles have routed arcs with overlapping interiors, by condition 2. Each retained cycle therefore expands to a closed walk; these walks remain vertex-disjoint and avoid the protected cycles. Extract a simple cycle from each walk, then replace the discarded cycles by the protected ones. This supplies $`k`$ cycles in $`D`$, a contradiction.

The older [paid-gate rule](https://github.com/1337isnot1337/solved-conjectures/blob/e74f0efd8750111d76caab443a84188abf7f805e/results/bermond-thomassen-digons/PAID-GATES.md) is the special case where only arbitrary repair tails are guarded and routed interiors are disjoint. The [shared-port and separate-cycle tests](https://github.com/1337isnot1337/solved-conjectures/blob/01ab7fc310ff02cc0832afa4cd10b6c33c19d05a/research/bermond-thomassen-compatible-repair-pairs.md) yield sufficient checks for omitting potential conflict pairs from condition 2. No check of pairwise linkage is required if all intersecting distinct-port pairs are guarded conservatively.

## Why the joint budget can help

For any $`k\ge3`$, take $`U`$ to have $`2k`$ vertices and let $`J`$ be the complete bidirected graph on $`U`$, so $`d=2k-1`$. Fix distinct heads $`h_1,h_2`$ and four different tails $`a,b,c,e`$ outside them. In the original digraph remove the four arcs $`a\to h_1,b\to h_1,c\to h_2,e\to h_2`$ and replace each by an arc from its tail to a new vertex $`z`$. Give $`z`$ arcs to $`d`$ vertices in $`U`$ including both heads. Add a digon on two more vertices $`p,q`$ and give each of them $`d-1`$ outgoing arcs into $`U`$. No other new arcs are needed. The original minimum out-degree is exactly $`d`$.

Remove $`S=\{z,p,q\}`$ and protect $`p\leftrightarrow q`$. Restoring the four missing arcs gives $`J`$ and all routes pass through $`z`$. Without discarding any cycle, the fixed paths are not certified: for example $`a\to h_1`$ and $`c\to h_2`$ can lie on two different digons. With guard $`G=\{h_1\}`$ that cross-bundle conflict and all analogous ones are covered. The two unguarded arcs share the head $`h_2`$ and cannot be used together. The guard pays for at most one discarded cycle. The start-private rule with one allowed unmatched tail cannot give routes to three deficient tails while avoiding the protected cycle: only $`z`$ remains as an interior vertex. This example distinguishes the certificates; it does not challenge the underlying packing conclusion.

## Finding a guard once the routes are fixed

Make a hypergraph on the retained vertices. For each arbitrary repair insert the set of its endpoints, of size at most two. For each pair of routed repairs with intersecting interiors that can occur on different cycles, insert the union of its two endpoint sets, of size at most four. A set hits every hyperedge exactly when it is a guard. A sound overestimate of the conflicting pairs gives a conservative certificate; in particular, one may insert every intersecting pair except those excluded by a proved incompatibility test. Given this list, a guard of size at most # Guarded repairs with protected replacement cycles

**Status:** completed joint suppression-and-replacement criterion for hypothetical minimum counterexamples. Direct written self-audit; no independent review, formalization, priority claim, or general resolution.

Let $`D`$ be a minimum-order counterexample at minimum out-degree $`d\ge k\ge 1`$. Delete a nonempty proper set $`S`$ and choose $`t`$ disjoint protected cycles inside it. Add missing arcs, temporarily allowing loops, to make the reduced digraph $`J`$ on $`U=V(D)\setminus S`$ have minimum out-degree at least $`d`$. Each added arc is either routed along a fixed original path through $`S`$ avoiding all protected cycles, or is arbitrary and not to be lifted. For a loop, the route is a simple directed cycle based at its retained vertex, with other vertices in $`S`$.

A guard set $`G\subseteq U`$ meets an artificial arc if it contains either endpoint. Suppose $`|G|\le t`$ and the following hold:

1. Every arbitrary added arc meets $`G`$.
2. For every pair of routed arcs whose paths share an interior vertex, if the pair can occur on two distinct vertex-disjoint cycles of $`J`$, then at least one of those two arcs meets $`G`$.

**Theorem.** No such construction exists in a minimum-order counterexample.

Indeed, $`J`$ has a packing of at least $`k`$ cycles by minimal order and the classical loop conversion. Discard every cycle using an artificial arc that meets $`G`$; each such cycle contains at least one different vertex of $`G`$, so at most $`t`$ cycles are discarded. All remaining artificial arcs are routed. No two different retained cycles have routed arcs with overlapping interiors, by condition 2. Each retained cycle therefore expands to a closed walk; these walks remain vertex-disjoint and avoid the protected cycles. Extract a simple cycle from each walk, then replace the discarded cycles by the protected ones. This supplies $`k`$ cycles in $`D`$, a contradiction.

The older [paid-gate rule](https://github.com/1337isnot1337/solved-conjectures/blob/e74f0efd8750111d76caab443a84188abf7f805e/results/bermond-thomassen-digons/PAID-GATES.md) is the special case where only arbitrary repair tails are guarded and routed interiors are disjoint. The [shared-port and separate-cycle tests](https://github.com/1337isnot1337/solved-conjectures/blob/01ab7fc310ff02cc0832afa4cd10b6c33c19d05a/research/bermond-thomassen-compatible-repair-pairs.md) yield sufficient checks for omitting potential conflict pairs from condition 2. No check of pairwise linkage is required if all intersecting distinct-port pairs are guarded conservatively.

## Why the joint budget can help

For any $`k\ge3`$, take $`U`$ to have $`2k`$ vertices and let $`J`$ be the complete bidirected graph on $`U`$, so $`d=2k-1`$. Fix distinct heads $`h_1,h_2`$ and four different tails $`a,b,c,e`$ outside them. In the original digraph remove the four arcs $`a\to h_1,b\to h_1,c\to h_2,e\to h_2`$ and replace each by an arc from its tail to a new vertex $`z`$. Give $`z`$ arcs to $`d`$ vertices in $`U`$ including both heads. Add a digon on two more vertices $`p,q`$ and give each of them $`d-1`$ outgoing arcs into $`U`$. No other new arcs are needed. The original minimum out-degree is exactly $`d`$.

Remove $`S=\{z,p,q\}`$ and protect $`p\leftrightarrow q`$. Restoring the four missing arcs gives $`J`$ and all routes pass through $`z`$. Without discarding any cycle, the fixed paths are not certified: for example $`a\to h_1`$ and $`c\to h_2`$ can lie on two different digons. With guard $`G=\{h_1\}`$ that cross-bundle conflict and all analogous ones are covered. The two unguarded arcs share the head $`h_2`$ and cannot be used together. The guard pays for at most one discarded cycle. The start-private rule with one allowed unmatched tail cannot give routes to three deficient tails while avoiding the protected cycle: only $`z`$ remains as an interior vertex. This example distinguishes the certificates; it does not challenge the underlying packing conclusion.

t`$ can be found or ruled out for that list by branching on the vertices of an uncovered hyperedge and reducing the remaining budget by one. This takes at most # Guarded repairs with protected replacement cycles

**Status:** completed joint suppression-and-replacement criterion for hypothetical minimum counterexamples. Direct written self-audit; no independent review, formalization, priority claim, or general resolution.

Let $`D`$ be a minimum-order counterexample at minimum out-degree $`d\ge k\ge 1`$. Delete a nonempty proper set $`S`$ and choose $`t`$ disjoint protected cycles inside it. Add missing arcs, temporarily allowing loops, to make the reduced digraph $`J`$ on $`U=V(D)\setminus S`$ have minimum out-degree at least $`d`$. Each added arc is either routed along a fixed original path through $`S`$ avoiding all protected cycles, or is arbitrary and not to be lifted. For a loop, the route is a simple directed cycle based at its retained vertex, with other vertices in $`S`$.

A guard set $`G\subseteq U`$ meets an artificial arc if it contains either endpoint. Suppose $`|G|\le t`$ and the following hold:

1. Every arbitrary added arc meets $`G`$.
2. For every pair of routed arcs whose paths share an interior vertex, if the pair can occur on two distinct vertex-disjoint cycles of $`J`$, then at least one of those two arcs meets $`G`$.

**Theorem.** No such construction exists in a minimum-order counterexample.

Indeed, $`J`$ has a packing of at least $`k`$ cycles by minimal order and the classical loop conversion. Discard every cycle using an artificial arc that meets $`G`$; each such cycle contains at least one different vertex of $`G`$, so at most $`t`$ cycles are discarded. All remaining artificial arcs are routed. No two different retained cycles have routed arcs with overlapping interiors, by condition 2. Each retained cycle therefore expands to a closed walk; these walks remain vertex-disjoint and avoid the protected cycles. Extract a simple cycle from each walk, then replace the discarded cycles by the protected ones. This supplies $`k`$ cycles in $`D`$, a contradiction.

The older [paid-gate rule](https://github.com/1337isnot1337/solved-conjectures/blob/e74f0efd8750111d76caab443a84188abf7f805e/results/bermond-thomassen-digons/PAID-GATES.md) is the special case where only arbitrary repair tails are guarded and routed interiors are disjoint. The [shared-port and separate-cycle tests](https://github.com/1337isnot1337/solved-conjectures/blob/01ab7fc310ff02cc0832afa4cd10b6c33c19d05a/research/bermond-thomassen-compatible-repair-pairs.md) yield sufficient checks for omitting potential conflict pairs from condition 2. No check of pairwise linkage is required if all intersecting distinct-port pairs are guarded conservatively.

## Why the joint budget can help

For any $`k\ge3`$, take $`U`$ to have $`2k`$ vertices and let $`J`$ be the complete bidirected graph on $`U`$, so $`d=2k-1`$. Fix distinct heads $`h_1,h_2`$ and four different tails $`a,b,c,e`$ outside them. In the original digraph remove the four arcs $`a\to h_1,b\to h_1,c\to h_2,e\to h_2`$ and replace each by an arc from its tail to a new vertex $`z`$. Give $`z`$ arcs to $`d`$ vertices in $`U`$ including both heads. Add a digon on two more vertices $`p,q`$ and give each of them $`d-1`$ outgoing arcs into $`U`$. No other new arcs are needed. The original minimum out-degree is exactly $`d`$.

Remove $`S=\{z,p,q\}`$ and protect $`p\leftrightarrow q`$. Restoring the four missing arcs gives $`J`$ and all routes pass through $`z`$. Without discarding any cycle, the fixed paths are not certified: for example $`a\to h_1`$ and $`c\to h_2`$ can lie on two different digons. With guard $`G=\{h_1\}`$ that cross-bundle conflict and all analogous ones are covered. The two unguarded arcs share the head $`h_2`$ and cannot be used together. The guard pays for at most one discarded cycle. The start-private rule with one allowed unmatched tail cannot give routes to three deficient tails while avoiding the protected cycle: only $`z`$ remains as an interior vertex. This example distinguishes the certificates; it does not challenge the underlying packing conclusion.

4^t`$ leaves and polynomial work per node. No bound on finding the routes or the protected cycles themselves is claimed.

Attribution: the classical loop conversion and one-arc contraction are restated in [Bang-Jensen, Wang and Wang, §4](https://arxiv.org/html/2610.11517v1#S4). The extension here combines an endpoint budget for competing routed arcs with protected cycles and permits overlap inside a single closed walk. The guard set is a certificate, not necessarily easy to find. Direct audit checked counting by original retained vertices rather than split copies, the closed-walk extraction, and preservation of vertex-disjointness across all replacements.
