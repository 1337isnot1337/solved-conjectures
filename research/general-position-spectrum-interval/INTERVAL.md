# Interval spectra of complete multipartite graphs and joins

Write $`g(D)`$ for the maximum size of a vertex set meeting every shortest directed path of the orientation $`D`$ in at most two vertices. Write $`c(F)`$ for the largest order of a transitively orientable induced subgraph of $`F`$, taking $`c(\varnothing)=0`$. An orientation is transitive when every two consecutive arcs imply a forward arc between their endpoints.

**Theorem.** Let $`G`$ be the join of an independent set $`X`$ of $`r\ge2`$ vertices and an arbitrary finite simple graph $`H`$ on $`s\ge1`$ vertices. All possible edges are present between $`X`$ and $`H`$. Its orientation spectrum is an interval if either

- $`G`$ has a Hamilton path, in which case the spectrum is exactly $`[2,r+c(H)]`$, or
- $`r>s+1`$.

In particular every such join with $`r\ge s-1`$ has interval spectrum. The result also implies the interval conjecture for every complete multipartite graph, including every complete bipartite graph. It does not determine the minimum in all cases or resolve the conjecture for arbitrary graphs.

## A lower band for any independent twin class

Let $`G`$ be any finite simple graph with a nonempty independent set $`X`$ of size $`r`$, every vertex of which has precisely the same open neighbourhood $`Y`$ of size $`s\ge2`$. Edges inside $`Y`$ and the rest of the graph are unrestricted. From any orientation one can reach an orientation with general position number at least $`\lceil 2r/s\rceil`$ by steps changing the number by at most one.

For an orientation write $`P_x\subseteq Y`$ for the out-neighbours of $`x\in X`$. Record the ordered relation
```math
R=\{(a,b)\in Y^2:\text{ some }x\in X\text{ satisfies }a\notin P_x,\ b\in P_x\}.
```
This records two-step passages through $`X`$ even if there are other routes between the two vertices. A passage is private to $`x`$ if $`x`$ is its only witness in $`X`$.

Changing one profile while preserving $`R`$ preserves directed distances between vertices other than the changed one. Indeed any path between such vertices through the changed vertex uses a two-step passage recorded in $`R`$. Replace it with any witness in the new orientation to obtain a walk of equal length. The reverse argument gives equality, including reachability. Collinearity of three distinct vertices is determined by the finite directed distance equalities in some order, so the maximum size of a general position set avoiding the changed vertex is unchanged. This maximum uses distances in the full orientation. Each full maximum is between this common value and one more.

Define a preorder on $`Y`$ by
```math
b\preceq a\quad\Longleftrightarrow\quad
(\forall x\in X)(b\in P_x\ \Longrightarrow\ a\in P_x).
```
Equivalently $`(a,b)\notin R`$, so the preorder is fixed by this relation. Every profile is upward closed. For one vertex $`x\in X`$, let $`H_x`$ be the set of heads $`b`$ of its current private passages. Replace $`P_x`$ by
```math
P'_x=\{y\in Y:\text{ some }b\in H_x\text{ satisfies }b\preceq y\}.
```
This is a subset of the old profile. No previously private passage through $`x`$ is lost, because its head remains in the profile and its tail stays out. All other old passages have witnesses away from $`x`$. No pair outside $`R`$ is introduced, because $`P'_x`$ is upward closed in the fixed preorder. Thus this is an allowed move.

Repeat whenever this strictly shrinks a profile, recomputing the sets of private heads after each step. The total profile size decreases, so the process terminates. At termination each profile is the upward closure of its current private heads, so every nonempty profile has at least one.

Let $`m`$ be the number of nonempty profiles, counting vertices. Let $`g`$ be the maximum size of a general position set chosen among those $`m`$ vertices, using distances in the whole final orientation. For a given label $`b\in Y`$, the vertices with $`b\in H_x`$ have pairwise incomparable profiles. If $`P_x\subseteq P_{x'}`$ for two such vertices, take a private passage $`(a,b)`$ for $`x'`$. Then $`b\in P_x`$ and $`a\notin P_x`$, contradicting privacy. Incomparable profiles have directed distance two in both directions between the vertices, so these vertices form a general position set and number at most $`g`$.

Suppose $`p`$ vertices have a singleton set of private heads. For $`H_x=\{b\}`$ the final profile $`P_x`$ is the principal upward closure of $`b`$. Every other profile containing $`b`$ contains $`P_x`$, so $`b`$ is not private to any other vertex as a head. Thus the singleton sets use $`p`$ distinct labels unavailable to other private-head sets. Counting incidences of private heads with the remaining nonempty profiles gives
```math
2(m-p)\le (s-p)g.
```
If $`m\ge2`$ then $`g\ge2`$, so $`2m\le sg`$. Every empty profile gives a sink, at directed distance exactly two from each nonempty profile vertex since they have the same neighbourhood. Hence all $`r-m`$ empty-profile vertices can be added to a general position set counted by $`g`$. None can be internal, and a path to such a sink of length two has its middle in $`Y`$. Thus the final number is at least
```math
r-m+g\ \ge\ r-m+2m/s\ \ge\ 2r/s.
```
When $`m\le1`$, all of $`X`$ is in general position by the same sink argument, and the bound holds as well.

Starting with a minimum orientation, this proves that every integer from the minimum through $`\lceil2r/s\rceil`$ occurs, whenever this range is nonempty.

## The upper interval along a path

Any general position set induces a transitive orientation. Otherwise it would contain two consecutive arcs without a forward shortcut, hence a geodesic on three vertices. Therefore the largest possible value on the join $`G`$ is at most $`r+c(H)`$. To attain it, make all of $`X`$ sources. In $`H`$ take $`c(H)`$ vertices inducing a comparability graph, orient them transitively, and direct all their boundary edges inside $`H`$ outward. Their union with $`X`$ is in general position, since no path between its vertices can leave and return and every reachable pair of distinct vertices is joined by an arc.

Take any path $`P`$ in $`G`$ containing at least two vertices of $`X`$. Write $`H-V(P)`$ for the graph obtained from $`H`$ by deleting those of its vertices on the path. Then the spectrum contains
```math
2+|X\setminus V(P)|+c(H-V(P)).
```
Orient the path forward and all other edges within its vertex set backward. Direct every cross edge from the path to the remainder, and orient that remainder by the preceding maximum construction. No directed path can leave the core and return, and no core arc advances more than one place. Thus the whole path is geodesic, so at most two core vertices may be selected. At most $`c(H-V(P))`$ residual vertices of $`H`$ may be selected, by transitivity. This gives the stated upper bound.

For equality take any two core vertices of $`X`$ and the displayed maximum set in the remainder. The only new pairs to check go from one of these two core vertices to the remainder. For a destination in $`H`$ the arc is direct. For one in $`X`$ the last step must come from a core vertex of $`H`$, as the remaining vertices of $`X`$ are sources within the remainder. A path to such a destination, if it exists, also makes its first step to some core vertex of $`H`$, which has an arc directly to the destination. Thus every shortest path in this case has length two with an unselected middle vertex.

Trim endpoints of $`P`$ one at a time as long as two vertices of $`X`$ can be kept. The final path has exactly two such vertices, one at each end. Shorten the intervening segment to a single vertex of $`H`$ by repeatedly deleting its first vertex and using the join edge to the next one. Every step keeps a path and deletes just one vertex. The formula stays fixed or increases by one, since adding one vertex to a graph can increase $`c`$ by at most one. At the final three-vertex path the formula gives $`r+c(H-v)`$ for some $`v\in V(H)`$, at most one below the maximum. Consequently every value between the formula for the original path and the maximum occurs.

If the graph has a Hamilton path, applying this to it gives every value from two up. Every pair of vertices is in general position, so this is the full spectrum.

## More vertices in the independent part

Suppose $`r>s+1`$. If $`s=1`$ the graph is a star, with the entire leaf set in general position and maximum $`r+1`$, so there is no gap. Assume $`s\ge2`$. On all $`s`$ vertices of $`H`$ and $`s+1`$ vertices of $`X`$ take an alternating path. The preceding formula and trimming give every value from $`r-s+1`$ to $`r+c(H)`$.

Orient the alternating path as a spanning geodesic of its induced subgraph as before. Replace each $`X`$ vertex on this path by a nonempty class of vertices with identical profile, distributing the $`r`$ vertices as evenly as possible. No general position set meets three distinct path positions. A subpath through those three positions lifts through the prescribed vertices, and any shortcut would project to a shorter walk. Each class has size at most $`k=\lceil r/(s+1)\rceil`$, so the number is at most $`2k`$.

Move excess copies one at a time into one class, always keeping every position occupied. This preserves the relation $`R`$ above because all original profiles remain present and no other profile is used. The number therefore changes by at most one per step. The final class has size $`r-s`$ and is in general position. No geodesic can have three vertices of the same profile, since the successor of the middle one gives a shortcut from the first. We now have every value from $`2k`$ through the maximum.

The lower band proved above suffices because
```math
r/s>r/(s+1)>k-1,\qquad
2k\le\lceil 2r/s\rceil+1.
```
The intervals meet or abut, or the minimum is already in the upper band.

## Consequences

For $`s-1\le r\le s+1`$ the two sides can be alternated to make a Hamilton path. If $`r=1`$ and $`s\le2`$ the same interval conclusion follows directly on at most three vertices, since every pair is in general position. Thus the join result covers all $`r\ge s-1`$ for nonempty sides.

A complete multipartite graph with a single part has a singleton spectrum. If all parts are singletons, the complete graph is gp-full by [Chandran et al., Theorem 4.21](https://arxiv.org/pdf/2604.15909v1#page=22). Otherwise take a largest part for $`X`$. If $`r\le s+1`$ there is a Hamilton path. Indeed, group vertices by nonincreasing part size and fill the odd positions first, then the even positions. Each group has size at most $`\lceil(r+s)/2\rceil`$. A group of that size must occupy all odd or all even positions, while no smaller group can cover consecutive path positions because their indices in the filling order differ by at least $`\lceil(r+s)/2\rceil-1`$. The other case $`r>s+1`$ is covered above. Thus the interval property holds for every complete multipartite graph.

## Relation to the conjecture

This proves [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25) for the graph classes above. Their Theorem 4.4 gives the maximum in terms of induced comparability graphs. Lemma 4.9 gives a spanning geodesic from a Hamilton path. Theorems 4.21, 4.28 and 4.29 cover complete graphs, a bipartite family with smaller part of size two, and balanced complete bipartite graphs. The [survey](https://users.fmf.uni-lj.si/klavzar/preprints/amc_3625.pdf#page=56) also asks for the full spectrum of complete bipartite and multipartite graphs. Determining every lower endpoint requires more than interpolation.

Cinna Davis’s [earlier bipartite proof](BIPARTITE.md) used redundant profiles to preserve distances and a construction with repeated vertices to reach an upper interval. We shrink the profiles of the witnesses themselves, retaining every ordered two-step passage. At a terminal family the private passages force a large general position set. This removes the imbalance condition on the bipartite case. The path argument also allows arbitrary edges on the other side. For endpoints see the [value-two classification](MULTIPARTITE.md). Separate written arguments handle [all traceable joins](TRACEABLE_JOINS.md) and [universal vertices over traceable components](UNIVERSAL.md). The [path bound](TRACEABLE.md) limits gaps for every graph with a long path. The [pseudoforest proof](UNICYCLIC.md) in [#2819](https://github.com/1337isnot1337/solved-conjectures/pull/2819) treats another family.

On 26 December 2026 the source check covered the [original paper](https://arxiv.org/abs/2604.15909v1), [survey](https://doi.org/10.26493/1855-3974.3625.8ef), [issue discussion](https://github.com/1337isnot1337/solved-conjectures/issues/878), prior branches and pull requests, [MathDB](https://mathdb.com/p/374233/the-interval-conjecture-for-general-position-spectra), OpenAlex and recent Hexagon and aiXiv records. We found no earlier proof for the entire multipartite class in this search. Clear1nsight used OpenAI Codex for the proof, formalization and finite checks. Separate Codex reviews checked the arguments, the definitions against the paper, and the computations.

## Lean verification

The formal statement in [GPJoins.lean](GPJoins.lean) uses a finite vertex type and an arbitrary map assigning vertices to parts. Two vertices are adjacent exactly when their parts differ. The theorem `multipartite_spectrum` gives integers $`a\le b`$ and proves that an orientation with general position number $`k`$ exists if and only if $`a\le k\le b`$. Theorems `join_spectrum` and `large_join_spectrum` cover the stated joins, and `traceable_spectrum` gives the exact endpoints in the Hamilton path case with at least two vertices in the independent part.

- [GPProfiles.lean](GPProfiles.lean) defines directed walks, betweenness and the general position number, then proves the lower interval `twin_band` in an arbitrary graph.
- [GPPaths.lean](GPPaths.lean) gives the path formula and the trimming argument. [GPClones.lean](GPClones.lean) handles repeated vertices. In Lean the convenient class bound is $`\lfloor r/(s+1)\rfloor+1`$, which still works since $`r/s>\lfloor r/(s+1)\rfloor`$.
- [GPJoins.lean](GPJoins.lean) constructs a Hamilton path by induction, choosing a largest available part different from the preceding one. This replaces the odd-even ordering above.
- [GPGeodesics.lean](GPGeodesics.lean) checks the equivalence with shortest paths without repeated vertices, the orientation convention and the use of induced transitive subgraphs.
- [GPShortJoins.lean](GPShortJoins.lean) and [GPLongJoins.lean](GPLongJoins.lean) bound the size of an independent part when two is attained. [GPValueTwo.lean](GPValueTwo.lean) proves the exceptional case and its converse (`Two.large_join_two`), then the full-spectrum classification (`Two.multipartite_full`).
- [GPTraceable.lean](GPTraceable.lean) proves the [gap bound for an arbitrary path](TRACEABLE.md) and both endpoints for a spanning path. It combines a change at a selected vertex with reversal of one arc.
- [GPBipartite.lean](GPBipartite.lean) gives [all scores from two through the order](BIPARTITE-TRACEABLE.md) in bipartite graphs with a spanning path, and score three in any traceable graph with at least three vertices.
- [GPWeightedOrder.lean](GPWeightedOrder.lean) proves the weighted order argument. [GPTop.lean](GPTop.lean) characterizes exactly when the score one below the maximum occurs. [GPBridges.lean](GPBridges.lean) gives the full interval in [traceable graphs with a bridge](BRIDGE.md), including the leaf case.
- [GPComparability.lean](GPComparability.lean) combines the [suffix constructions](GPSuffixScores.lean), [induced path orders](GPPathOrder.lean) and [two-clique case](GPTwoCliques.lean) to give the [comparability suffix theorem](COMPARABILITY.md).
- [GPBounded.lean](GPBounded.lean) gives the [maximum degree bound](SEPARATED.md) using two separated paths. [GPNoOdd.lean](GPNoOdd.lean) combines [adjacent high-degree vertices](GPDoubleStar.lean) and [path chord arguments](GPShortChords.lean) in [graphs without triangles and five-cycles](ODD-GIRTH.md).
- [GPCutVertex.lean](GPCutVertex.lean) proves the full interval for a [traceable graph with a cut vertex](CUT-VERTEX.md). The [two-end theorem](GPAnticomplete.lean) and [separating pair argument](GPAnticompleteCuts.lean) also handle [a consecutive pair in the triangle-free case](ANTICOMPLETE.md).
- [GPConsecutivePair.lean](GPConsecutivePair.lean) covers [consecutive separating vertices](CONSECUTIVE-PAIR.md) without a triangle restriction. Its [one-side transfer](GPPairTransfer.lean) uses an [order with a prescribed first vertex](GPPairOrder.lean).
- [GPEndpointCut.lean](GPEndpointCut.lean) treats a [cut vertex after deleting a Hamilton path endpoint](ENDPOINT-CUT.md). [GPHamiltonianCut.lean](GPHamiltonianCut.lean) rotates a Hamilton cycle to cover any separating pair and proves the degree-two corollary.
- [GPDegreeFull.lean](GPDegreeFull.lean) gives the [exact spectrum for every traceable graph with a vertex of degree two](DEGREE-TWO.md). [GPCrossTerminal.lean](GPCrossTerminal.lean) and [GPDegreeFar.lean](GPDegreeFar.lean) handle the cases with and without a crossing edge of small exterior capacity.
- [GPTwinFull.lean](GPTwinFull.lean) covers a [clique with two common outside neighbours](CLIQUE-EAR.md). It uses [orientations within the clique](GPTwinUpper.lean) for high scores and [moving a vertex onto a geodesic](GPTwinGate.lean) for lower scores. [GPTwinSmall.lean](GPTwinSmall.lean) gives the corollary for a component of order at most two after deleting two vertices.
- [GPMiddle.lean](GPMiddle.lean) proves the [inclusive interval through the outside capacity](SEPARATED-MIDDLE.md) for a segment with arbitrary chords. [GPMiddleReposition.lean](GPMiddleReposition.lean) places a prescribed traversal in a Hamilton order.
- [GPPathComponent.lean](GPPathComponent.lean) proves the [full interval for a path component](PATH-COMPONENT.md) with [a capacity step](GPPathComponentUpper.lean) above the exterior bound.
- [GPComponentClique.lean](GPComponentClique.lean) proves the [clique component theorem](CLIQUE-COMPONENT.md) via [a tournament construction](GPComponentTournament.lean) and [the three-clique case](GPComponentTriple.lean). [GPComponentSmall.lean](GPComponentSmall.lean) gives the [corollary for at most three vertices](CLIQUE-COMPONENT.md#three-vertices).
- [GPDualMiddle.lean](GPDualMiddle.lean) gives the [full interval](HIGH.md) when a vertex remains outside the segment and its two attachments. It combines the preceding proofs with [two exclusion orders sharing a vertex](DUAL.md) and [forcing outside the segment](GPDualForce.lean).
- [GPTwoCut.lean](GPTwoCut.lean) gives the [full interval for every traceable graph with a separating pair](TWO-CUT.md). It uses the [lower range for two anticomplete noncomplete ends](LONG-ENDS.md), [transfer](GPScatteredTransfer.lean) from a fixed orientation and [growth of a suffix](GPScatteredGrowth.lean).
- [GPLongEnds.lean](GPLongEnds.lean) proves the [distant endpoint theorem](LONG-ENDS.md#distant-endpoints) using the lower range for separated ends and [a pair of induced paths](SEPARATED.md).
- [GPThreeCut.lean](GPThreeCut.lean) gives the [full interval when three vertices separate two noncomplete ends](THREE-CUT.md) of a Hamilton path. It uses the [connector argument](GPThreeConnector.lean), [two forced shortcuts](GPThreeForce.lean) and a [prefix rotation](GPThreeReroute.lean).
- [GPGeoTerminal.lean](GPGeoTerminal.lean) proves that a connected [terminal set with a cut vertex](TERMINAL-CUT.md) attains its capacity in the full graph when the set admits no transitive orientation. [GPGeoSuffix.lean](GPGeoSuffix.lean) covers every Hamilton suffix with a cut vertex, using the [shortest-path argument](GPGeoPotential.lean) and [a single-edge reversal](GPGeoReversal.lean).
- [GPSourceForce.lean](GPSourceForce.lean) and [GPSourceAnchor.lean](GPSourceAnchor.lean) prove the [source and sink theorems](SOURCE-FORCE.md).
- [GPHamilton.lean](GPHamilton.lean) gives the [full spectrum for every graph with a Hamilton path](HAMILTON.md), using [successive splits by neighbourhood](GPPivotOrder.lean), [restoration](GPPivotRestore.lean) and [a forced crossing](GPHamCross.lean).
- [GPTouchUpper.lean](GPTouchUpper.lean) gives the [interval above the capacity of a path complement](PATH-TOUCH.md) under a contact condition. [GPTouchTriple.lean](GPTouchTriple.lean) also gives the range starting four above this capacity when the first three path vertices induce a path.
- [GPApexLeaf.lean](GPApexLeaf.lean) proves the [exact spectrum after adjoining a leaf](LEAF.md) to a traceable graph. [GPApexGeoSpectrum.lean](GPApexGeoSpectrum.lean) proves the spectrum is $`[3,9]\cap\mathbb Z`$ in the [nine-vertex example](LEAF.md#a-nontraceable-example).
- [GPAlmost.lean](GPAlmost.lean) proves the [interval for any graph with a path missing one vertex](ONE-VERTEX.md). The [two cuts](GPAlmostOut.lean), [distance bounds](GPAlmostAlgebra.lean) and [path rotation](GPAlmostRotate.lean) rule out a missing score at least three when the omitted vertex has multiple neighbours. [GPApexThree.lean](GPApexThree.lean) attains three directly in that case.
- [GPCycleInterval.lean](GPCycleInterval.lean) proves the [interval for cycles with independent copies](CYCLE-CLONES.md). [GPCycleCover.lean](GPCycleCover.lean) proves the exact disjoint path count for the alternating examples. [GPCycleMinimum.lean](GPCycleMinimum.lean) determines the [lower endpoint](CYCLE-MINIMUM.md) for every cycle of length at least five, using [two-position selections](GPCycleSelection.lean) and the exclusion of [long](GPCycleLong.lean) and [short](GPCycleShort.lean) arcs traversable in both directions in the balanced case.
- [GPModule.lean](GPModule.lean) proves the [upper interval outside an arbitrary module](MODULE.md) and the full interval when both parts are traceable. [GPModuleGlue.lean](GPModuleGlue.lean) checks the cut formula and [GPModuleExample.lean](GPModuleExample.lean) checks a nontraceable example.
- [GPSplitHigh.lean](GPSplitHigh.lean) proves the [upper interval across a split](SPLIT.md). [GPSplit.lean](GPSplit.lean) gives the interval for two traceable parts joined by one bridge and [score four](LOW-SPLIT.md#what-lean-verifies) across a nonempty split when the capacity is at least four.
- [GPFour.lean](GPFour.lean) gives [every score from four through the maximum](ALL-FOUR.md) for two traceable parts with a nonempty split. This includes the [single-contact argument](SINGLE-FOUR.md).
- [GPCutInterval.lean](GPCutInterval.lean) proves the [interval with a cut vertex](SINGLETON.md). The [score-three corollary](GPCutParts.lean) holds for any connected graph with a cut vertex and two traceable parts.
- [GPContactEnd.lean](GPContactEnd.lean) gives an [interval with a contact endpoint](ENDPOINT.md).
- [GPDegreePath.lean](GPDegreePath.lean) gives a [shorter degree-two bound](DEGREE-TWO-SHORT.md) in terms of the clique number. [GPTriangleDegree.lean](GPTriangleDegree.lean) completes the triangle-free case with a [direct proof of scores five through seven](DEGREE-TWO-SHORT.md#scores-five-through-seven-without-enumeration).
- [GPTriangleBand.lean](GPTriangleBand.lean) proves the [upper interval for triangle-free traceable graphs](TRIANGLE-FREE.md#reduction-to-the-terminal-vertices). The small-score part uses a separate C++ search.

Run the [verification script](verify_interval.sh) from the repository root with the pinned Lean dependencies built.

```sh
cd lean
lake env bash ../research/general-position-spectrum-interval/verify_interval.sh
```

Clear1nsight used OpenAI Codex for the separating-pair, degree-two, clique extension, terminal cut, three-vertex separation, Hamilton path, omitted vertex, cycle, module and split proofs and their formalization. The script compiles 291 modules with warnings treated as errors on Lean 4.35.0. It checks 144 conclusions, audits 1,022 public theorems for axioms and replays all modules with `leanchecker`. The audit includes the simplification lemma `mem_remaining` in [GPPivotSplitDefs](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/general-position-spectrum-interval/GPPivotSplitDefs.lean). Only subsets of `propext`, `Classical.choice` and `Quot.sound` were used.

## Finite checks

From the directory containing this note run the following commands with Python 3.10 or newer.

```sh
python3 -I -B check_profiles.py
python3 -I -B check_shrink_graph.py
python3 -I -B check_join.py
python3 -I -B check_multipartite.py
```

The [profile tests](check_profiles.py) cover 2,038 strict changes in twelve larger families. The [graph tests](check_shrink_graph.py) cover 160,554 orientations up to permutation of the independent class, checking directed distances and the general position number for 78,603 changes and the lower bound in 98,742 terminal orientations. These allow absent edges outside the class.

The [join tests](check_join.py) use all labelled graphs on one through five vertices on the other side, with $`2\le r\le7`$. Of 6,594 joins, 6,581 meet the hypotheses. The script checked 54,132 path or maximum constructions and 2,488 orientations with repeated profiles. The [multipartite checks](MULTIPARTITE.md#finite-checks) also compute complete spectra through order six.
