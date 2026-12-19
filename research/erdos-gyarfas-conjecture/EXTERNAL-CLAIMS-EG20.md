# Auditing proposed global proofs of Erdős–Gyárfás

Research note for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026.
The question asks whether every finite nonempty simple graph of minimum degree at least three has a simple cycle of length $`2^k`$ for some $`k\ge 2`$.
It remains open in this audit. All counterexamples below concern intermediate assertions.
The [source register](EG20-SOURCES.md) records versions, earlier work and coverage limits.
This is a written argument with a [finite cross-check](verify_eg20_audit.py) and no independent review or Lean verification.

## A false conclusion at every scale of a withdrawn proof

[Lucas Parobek, Theorem 2.10(b)](https://github.com/doublegate/Erdos_64/blob/f0bb9ca89352c3cd4f67e4a649b694fd05304af2/paper/manuscript.tex#L464-L495)
claims the following. Write $`t=2^k`$ for $`k\ge4`$, and let $r$ count the adjacency eigenvalues with square nine. The horizon is

```math
N_k(r)=\left\lfloor\frac{r(2^{2t}+6\cdot 2^t+2)}{2(2^t-1)}\right\rfloor.
```

A simple 2-edge-connected cubic graph of order $`N_{k-1}(r)\lt n\le N_k(r)`$ and $`n\ge 50`$ with no simple dyadic cycle up to $t$ is claimed to have a simple cycle of length $2t$.
The author [withdrew the proof](https://github.com/doublegate/Erdos_64/commit/afafdbbee229cf68bdb3f785bb6f02bfba6b1573).
One issue is the contribution of nonsimple closed nonbacktracking walks to the Hashimoto trace.
Here the proposed conclusion itself fails on the stated interval.

**Proposition 1.** For every such $k$ there is a Hamiltonian simple cubic graph with $`r=1`$, order $`7\cdot 2^{t-4}`$ in this interval, and least dyadic simple-cycle length exactly $4t$.

### Planted girth

For integers $`g\ge3`$ and even $`m\ge 2^{g+1}`$, there exists a cubic graph on $m$ vertices with a Hamiltonian cycle and girth exactly $g$.
The following greedy exchange gives the needed version of the classical large-girth construction.

Start with a cycle of length $m$ numbered from zero. Keep the chord joining 0 to $g-1$ throughout. These edges give girth $g$. Extend the one-edge matching of chords on this cycle, maintaining girth at least $g$. While the matching is incomplete let $x$ be an unmatched vertex. If another unmatched vertex is at distance at least $g-1$ from $x$, join them.
Otherwise choose any other unmatched vertex $y$, which exists by parity.
Let $D$ be the union of the radius $g-2$ balls at $x,y$. All unmatched vertices lie in $D$. Each ball has size at most

```math
1+2+\cdots+2^{g-2}=2^{g-1}-1
```

because its root has degree two and all degrees are at most three.
At least $`m-2\lvert D\rvert\ge 4`$ vertices outside $D$ have their mates also outside. Thus we can choose a matching edge $uv$ outside $D$ other than the planted chord.
Delete $uv$ and add $xu,yv$.

Any new cycle using just one new edge has length at least $g$ by the distance test.
With both new edges, the two remaining paths either join $x$ to $v$ and $y$ to $u$ (both distances at least $g-1$), or join $x$ to $y$ and $u$ to $v$. In the latter case the $u,v$ path after deletion has length at least $g-1$ by the old girth. This proves the invariant. The matching grows at each step. Both the Hamiltonian cycle and the planted $g$-cycle survive.

### The substitution and the exact scale

Take $`m=2^{t-4}`$ and $`g=\lfloor 2t/3\rfloor+1`$.
For $`t=16`$ we have $`g=11`$ and $`m=2^{g+1}`$. For $`t\ge32`$ we have $`t-4\ge 2t/3+2`$, so the construction applies again.
Replace each vertex by the seven-vertex graph $H_7$ of [Exoo](https://arxiv.org/abs/1403.5636), using the path spectra and projection in [Daniel Garcia, Section 3](https://arxiv.org/abs/2609.04686).
Its vertices are $u,v,w,a,b,c,d$, with edges

```math
va,\ ab,\ bw,\ cv,\ wd,\ ac,\ cu,\ ud,\ db.
```

Use the three terminals $u,v,w$ once apiece for the incident edges of the base, in any order. The following small table can also be checked by enumerating the simple paths in this displayed graph.

| Object in $H_7$ | Attainable lengths |
| --- | --- |
| Cycle | 3, 5, 6, 7 |
| Path from $u$ to $v$ or $w$ | 2, 3, 4, 5, 6 |
| Path from $v$ to $w$ | 3, 4, 5, 6 |

The new graph is simple and cubic. Each visited copy on a crossing simple cycle uses two edges of its three-edge cut by parity and connectedness. Consequently the cycle projects to a simple cycle of the base. Conversely, on a base cycle we may choose the internal paths independently. Each visit contributes an internal path and one joining edge. Length six is always available internally, so the Hamiltonian cycle lifts to a Hamiltonian cycle. In particular the graph is 2-connected. Triangles make it nonbipartite, so its unique eigenvalue of absolute value three is the simple eigenvalue three.

Internal cycles avoid dyadic lengths. A crossing cycle has length at least $`3g>2t`$. The planted cycle lifts to **every** length from $4g$ to $7g$, since each internal spectrum includes 3 through 6. This interval contains $4t$ because $`g\le t`$ and $`7g>14t/3`$. Finally, division gives

```math
N_{k-1}(1)=2^{t/2-1}+3 \lt 7\cdot 2^{t-4}\le 2^{t-1}+3=N_k(1).
```

Indeed, with $`K=2^t`$ the quotient for $r=1$ is $`K/2+3+9/(2(K-1))`$. This proves Proposition 1.

For $k=4$ the interval is $`131\lt n\le32771`$ and the example has $n=28672$. The checker constructs the 4096-vertex base with ten matching exchanges. It checks the spanning cycle, chord, degrees and absence of collisions in every radius-five nonbacktracking tree. Any cycle of length at most ten would cause a collision. The graph with 28672 vertices is handled by the exact substitution argument.

[M. Olsen’s earlier gap-64 record](https://github.com/mcolsen/erdos-gyarfas/blob/9a6cf9b78a30671806d5a72b6849e2889852e3b2/chat/experiments/02-gap64/research_note.md#L182-L204) already uses repetition of an eight-step walk inside the same small graph to warn against treating trace zero as necessary. Even a **positive** trace at the forbidden scale is compatible with this example. In $H_7$ the triangle $v,a,c,v$ and the five-cycle $c,a,b,d,u,c$ give $c,a,v,c,a,b,d,u,c$. This length-eight closed walk has no reversal, including at its join. Repeating it gives a closed nonbacktracking walk of length $2t$ for every scale above. Hence all of the trace at $2t$ can come from nonsimple walks.

## What the entropy argument would have to count

[Guillem Duran-Ballester's August deposit](https://zenodo.org/records/22019344) and the [revised source](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex#L8337-L8414) have different conclusions.
The revision explicitly leaves the inference in `lem:barrier-failure-overlap` open.
The next observations concern its definitions, including the [definition of a state](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/hypostructure/Hypostructure/Graph/BarrierOverlapSystem.lean#L53-L129).
We use the text of the source, without running the formal project.

### The obstruction collapses to one coordinate

Fix a scale, row, earlier data and a nonempty fibre of labelled graphs as in `def:barrier-overlap-system`.
Each window has a deterministic state. If every singleton window takes at most $`F_{a,b}`$ values on this fibre, **every order** of every subfamily satisfies its bound. Indeed, conditioning on more state values restricts the set of graphs and can only remove possible values of the next coordinate. Consequently any bad family contains a bad singleton. All inclusion-minimal obstructions under this definition have size one. This argument also works if the test is quantified over several starting fibres, by applying it separately in each.

For cubic graphs there is a stronger numerical fact. Write $P$ for a fixed induced path on 13 vertices numbered 0 through 12. An exterior label is the nonempty set of positions adjacent to a specified exterior vertex. The concatenation of the two outside arms must be simple, both lengths positive. Its first and last vertices can each have at most two neighbours on $P$. Its middle vertex can have at most one. Even allowing all such attachments and one absent state, there are at most

```math
1+13\left(13+\binom{13}{2}\right)^2=107654
```

possible values. This is **less than every original** $`F_{a,b}`$. Thus even a one-window obstruction of the stated kind is impossible on a cubic fibre. Fixing $m=3n/2$ and minimum degree three forces every member of the fibre to be cubic. Neither argument requires the circuit closing the outside arms to be simple.

For reproducibility, the original row counts use the 399 nonempty labels with no pair at distance 2 or 6. For $s>0$ put

```math
C_s(U,V)\quad\Longleftrightarrow\quad
s+2+\lvert i-j\rvert\notin\{4,8,16,32\}
\quad(i\in U,\ j\in V).
```

For $`a,b\ge1`$, $`a+b\le14`$, count triples $`(S,A,T)`$ satisfying $`C_a(S,A)`$ and $`C_b(A,T)`$ to obtain $`W_{a,b}`$. Impose $`C_{a+b}(S,T)`$ as well to obtain $`F_{a,b}`$. Define $`c=\log_2\prod_{a,b}(W_{a,b}/F_{a,b})`$.
The checker uses exact integer comparisons for the bounds on $c$.

| Table | $`W_{1,1}`$ | $`F_{1,1}`$ | $c$ |
| --- | --- | --- | --- |
| Original 91 rows | 543958 | 111286 | strictly between 118 and 119 |
| Same 91 rows, endpoint size at most two and middle size one | 24680 | 11612 | strictly between 53 and 54 |

The minimum original $`F_{a,b}`$ is 111286. The restricted table is a diagnostic calculation. Neither column ratio bounds probabilities without a statement on multiplicities.

In particular [node 170](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex#L8692-L8723) asks for $`W_{a,b}\lvert S\rvert\le F_{a,b}\lvert A\rvert`$ where $A$ is the prior set of **graphs** and $S$ the surviving graphs at a coordinate. A nonempty fibre with only absent completions survives intact and fails that inequality whenever $`F_{a,b}\lt W_{a,b}`$. The revised manuscript itself identifies absence and multiplicity as problems. The singleton argument above explains why the proposed obstruction cannot certify a necessary interaction between different windows.

### A relabelling bound even when the packing is maximum

Write $p$ for the number of specified disjoint induced 13-vertex paths (windows). A graph is blocked if no dyadic simple cycle meets any window. Let $B$ be any class of such graphs closed under relabelling all unmarked vertices and permuting the windows as whole ordered paths. The whole blocked class has this invariance. Connectivity, absence of bridges, global dyadic avoidance and the requirement that the packing be maximum are all individually invariant as well. A fibre with fixed exterior edges need not be invariant. The following argument applies at the whole-class stage.

**Proposition 2.** Suppose $B$ contains a connected cubic graph on $n$ vertices. Then

\lvert B\rvert\ge
\lvert B\rvert\ \ge\
\frac{(n-13p)!\,p!}{6n\,2^{n-1}}.
```

Indeed the indicated permutations act on the graph and the stabilizer embeds in its automorphism group. An automorphism of a connected cubic graph is specified by the image of a root, the order of its three neighbours and, exploring vertices in a fixed rooted spanning-tree order, at most two choices at each remaining vertex because the image of its parent is already known. This gives the denominator.

If $`n=O(p)`$ as $`p\to\infty`$, Stirling's bounds give $`\log_n\lvert B\rvert\ge n-12p-o(p)`$ uniformly, including $n=13p$. The number of all labelled graphs with $m=3n/2$ edges is at most $`\binom{\binom n2}{m}=n^{3n/2+o(p)}`$. Hence any global bound of the form in [node 171](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/to_formalize/erdos_64_proof.tex#L8730-L8786),

```math
\lvert B\rvert\le\binom{\binom n2}{m}\,n^{-(c-o(1))p},
```

requires $`c\le 12+n/(2p)+o(1)`$. In particular, a cap $`n\le 82p`$ already prevents the cubic restricted rate in the table along an unbounded family. This observation alone does not supply such a family with global dyadic avoidance.

### A concrete Hamiltonian obstruction for the class as defined

The [earlier note by edo](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/blocked_class_note-1.pdf) gives an obstruction on $66p$ vertices with a maximum packing, using pendant blocks and disjoint unions. Here is a variant with a spanning cycle. It uses the membership conditions of `def:blocked-class`, which fix the window positions and require induced paths and blocking in a counted graph. They do not require the windows to be a maximum packing in every counted graph.

A diamond is $K_4$ with one edge removed. Its two degree-two vertices are its poles. Use two types of modules.

* A pair consists of adjacent vertices $a,b$ and a disjoint diamond, with $a,b$ joined to separate poles. The two terminals are $a,b$.
* A compulsory diamond has its poles as terminals.

Arrange $`p=27\cdot2^s`$ repetitions, $`s\ge0`$, of seven pairs followed by eight compulsory diamonds in a ring. Join the second terminal of each module by one edge to the first of the next. This is a simple cubic graph on $`(7\cdot6+8\cdot4)p=74p`$ vertices. Taking a spanning three-edge path across each diamond gives a Hamiltonian cycle.
In each run of seven pairs, mark the first 13 of the 14 consecutive terminals. They induce a path.

A cycle inside a diamond misses every window. A local cycle meeting a pair terminal has length 5 or 6. Any cycle crossing a join must use all joins by parity on each two-edge cut. Counting the outgoing join once, a pair contributes 2, 5 or 6 and a compulsory diamond contributes 3 or 4. Thus a crossing cycle has length in

```math
[38p,74p]=[1026,1998]\cdot2^s,
```

strictly between consecutive powers of two. All marked paths are blocked. Proposition 2 now bounds $c$ by $`49+o(1)`$, below even the restricted rate. This refutes such a uniform estimate on the indicated blocked class even with 2-connectivity imposed. The construction has internal 4-cycles and admits extra disjoint induced paths in the padding. It gives neither a globally avoiding graph nor an example with a maximum marked packing. The implication conditional on **all** graph-count inequalities at node 170 is unaffected.

### What happens at a maximum packing in a hypothetical cubic example

Here is a separate **conditional** calculation. Assume the density input reported in [the author's register under Density theorem](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md#density-theorem). It says that a connected subcubic graph without a 4-, 8-, 16- or 32-cycle and without an induced 13-vertex path has $`8e\le11v`$ or is $X_{15}$. The register reports a finite catalogue and computational certificates. I did not audit that catalogue. Its exceptional graph has graph6 string `N?AA@AODAOP_KGGoGH?` and degree-two vertices 4, 6, 9 in zero-based order. We use the author's window-exchange idea.

**Proposition 3 (assuming the density input).** In any connected cubic graph avoiding those four lengths, a maximum packing of $p$ disjoint induced 13-vertex paths satisfies $`n\le76p`$.

Delete the windows. For a component with $v$ vertices, $e$ edges and $d$ edges to the packing, $`d=3v-2e`$. The ordinary density bound gives $`v\le4d`$. Each exceptional component has $v=15,d=3$ and costs three extra vertices. The total exit budget is at most $15p$ since a cubic induced 13-vertex path has 15 outgoing edges. It remains to bound the number of exceptional components by $p$.

In the exceptional graph, simple paths between any two of the three exits realize every length from 5 to 14. Thus two landings on the same window have separation at least ten, since separation 0 through 9 completes a 16-cycle. Also each exit starts an induced path on 11 vertices. Explicit witnesses in the given order are

```text
4 10 1 6 13 2 12 8 0 5 9
6 1 10 4 11 5 9 3 12 2 7
9 3 8 0 11 4 10 1 6 13 2
```

Two **distinct** exceptional components landing on the same window cannot have disjoint two-vertex window segments containing their respective landings. If they did, append each segment to the respective 11-vertex arm. Separation excludes chords, and the two new windows would replace one in a maximum packing.

There are therefore at most three exceptional incidences per window. If only one component lands, this is immediate. If several land, an individual component cannot have two landings, since these would be at least ten apart and one could pair the more distant one with a landing of another component. For distinct components, positions differing by at least two admit disjoint adjacent pairs containing them (for distance two, direct at least one pair outwards). Consecutive interior positions do too. The only remaining possibilities are a single position, or two positions forming a terminal pair of the window. The endpoint of a window has capacity two and its neighbour has capacity one. This proves the incidence bound. Each exceptional component consumes three such incidences. Hence $`n\le13p+4\cdot15p+3p=76p`$.

Combining Propositions 2 and 3 gives $`c\le50+o(1)`$ on any unbounded family of connected cubic globally avoiding examples, even when the marked packing must be maximum, under that density input. This is a restriction on a proposed proof method. It gives no existence assertion for such a family.

## Other advertised resolutions

### Anderson's resonance and maximum overlap

[Forrest M. Anderson, Package C](https://zenodo.org/records/18106719), Lemma C.2 and Theorem C.2, invokes a spectral test and then selection of two cycles of maximum overlap. For adjacency matrix $A$, positivity of $`\mathop{\mathrm{tr}}(A^4)`$ holds in every graph with even one edge, by traversing it back and forth twice. The Petersen graph has degree three and girth five. Even the nonbacktracking analogue at higher scales has the problem illustrated by Proposition 1.

Here is a separate warning about the operation on simple cycles. Under the interpretation of overlap as the number of common edges, **even the unique maximizing pair** can have disconnected symmetric difference in a connected simple cubic graph with no dyadic cycle below any prescribed finite threshold.

Take two copies of a square numbered cyclically $0,1,2,3$. Subdivide each horizontal edge to length three. Join corresponding corners by four disjoint paths of the same length $L$, divisible by three.
For each vertex currently of degree two, use its own fresh copy of a fixed cubic graph of girth above the threshold with one edge subdivided. Join the vertex by a bridge to that subdivision vertex. Such a cubic graph exists by the planted-girth construction. Choose $L$ larger than the order of a subdivided copy and larger than 12. The resulting graph is cubic. Every cycle lies in the core or a single attached copy. Core cycle lengths are multiples of three and attachment cycles exceed the threshold.

A simple cycle using all four joining paths must use a perfect matching of the original sides on each square. The two matchings must be different under the correspondence of corners, or there would be two cycles. Thus precisely two simple cycles use all four paths. Their common edges are exactly those paths, of total size $4L$. Every other cycle has length at most $2L+24$ in the core or at most the order of an attachment, both strictly smaller than $4L$. The maximizing pair has symmetric difference equal to the **two disjoint** subdivided squares. If instead one requires the intersection to be one common path, the length formula for the resulting cycle is valid, but the paper supplies no proof of a choice that makes that length dyadic or a decreasing quantity forcing convergence. A large 2-adic valuation alone allows arbitrary odd factors. These examples do not address a strengthened statement restricted to minimal counterexamples.

Worker eg15 also identified a separate problem in Package A. Lemma 2.1 gives at least $n+1$ fundamental cycles under the degree sum bound. In $K_4$ there are three fundamental cycles, and the star spanning tree yields three triangles. Thus a prescribed fundamental basis need not exhibit a power of two.

### Fixed small lengths

[Jonas Jakob Gebendorfer's surviving abstract](https://api.datacite.org/dois/10.5281/zenodo.18232846) asserts a 4- or 8-cycle from degree three. The [linked version](https://zenodo.org/records/18232847) was withdrawn by the owner on 13 January 2026. The girth-at-least-five step fails on any cubic graph of girth nine or more. For the triangle case replace each Petersen vertex by a triangle with three separate terminals. Every nonlocal simple cycle projects to a simple Petersen cycle and has length at least ten. Every local one has length three.

There is also a witness using the repository's [95-vertex example](../../results/erdos-gyarfas-abelian-covers/sharpness.py). Join corresponding degree-two vertices in two copies by a matching. The join vertices in one copy lie over 4. Distinct such vertices have disjoint neighbourhoods over 0 and 1, with no edges inside the union of those neighbourhoods. Their distances are at least four. Hence any crossing cycle has length at least ten and the resulting graph is cubic without 4- or 8-cycles. The 32-cycle in each copy survives.

[The hard-class project](https://github.com/staticroostermedia-arch/eg64-hard-class/blob/42bf6c52446970931ecffb1be86223202b82b169/STATUS_REFUTATION.md) already retracts the implication from cubic bipartite and no 4- or 8-cycle to a 16-cycle. A component of the bipartite double cover of a cubic graph of girth at least 17 gives a counterexample. A simple cycle in that cover projects to a closed nonbacktracking walk containing a simple cycle, so the girth cannot decrease. The dependent cubic argument cannot use the stated implication.

### The second Gebendorfer manuscript

The author labels the [14 January paper](https://zenodo.org/records/18249575) falsified. The following tests concern that version. The subsequent honeycomb toroidal graph paper has a restricted target.

* **Theorem 4.2.** The edge-local assertion of two cycles differing by two fails on the cubic 2-block $K_4$, where all lengths are three or four. Even if one could find such a pair through every edge of a larger graph, this would not place a cycle of prescribed length in the pair.
* **Theorem 5.5.** At any power of two $`L\ge8`$, the two even lengths $L-2,L+2$ can occur in a Hamiltonian cubic graph with **no other simple cycle lengths through $L+2$**. To see this, begin with a sufficiently long even cycle, add two chords cutting off disjoint arcs of lengths $L-3,L+1$ and leave more than $L+2$ edges in each separating arc. The only cycles of length at most $L+2$ are the two planted ones. Apply the matching exchange from Proposition 1 with $g=L+3$, protecting both chords. Take the initial order at least $`2^{g+1}+2`$ so at least three matching edges are outside the two balls when a switch is needed. The only step requiring a girth check on an old edge is the detour around the deleted matching edge. It belongs to neither short cycle, so every such detour has length at least $g-1$. This preserves precisely the two short cycles. The example refutes closure across the missing middle length even when all lower dyadic lengths are absent.
* **Lemmas 7.5 and 7.6.** Five identical integers refute the claimed difference-two conclusion within width six. The distinct sequence $`\ell_j=3j`$, $`0\le j\le9`$, has adjacent jumps at most three and never has difference two.
* **Lemma 7.7.** In the triangle expansion of Petersen above choose a joining edge $uv$, and choose $x,y$ among the other vertices in the respective endpoint triangles. Take the $x,y$ path using direct edges to and from $uv$ and the one taking the two-edge detour in both triangles. Their lengths are three and five. They are the unique paths of these respective lengths within their union. Their shared edge $uv$ is internal, with no shared initial or terminal edge. This refutes the stated uncrossing even for a difference of two. It is also the reason that the indicated use of this lemma in 7.8 cannot be taken for granted.

### A generated DFS submission

Worker eg18 flagged the [13 August merged submission attributed to Charles Edou Nze via Jules](https://github.com/flouzzy/erdos-problems/blob/37e74dd85d7abaf3845ac59e4dd2ef4dfb662672/inprogress/04-Erdos-Gyarfas/proof.tex#L65-L94). Its three terminal cycle lengths need not include a dyadic one, even for a DFS spanning path on an actual cubic graph without a 4- or 8-cycle. Number the Petersen outer rim from zero through four, put vertex $5+i$ on the spoke at $i$, and use steps of two around the inner rim. Take the base path

```math
0,1,2,3,4,9,6,8,5,7.
```

In the triangle expansion, follow it visiting all three vertices of each triangle, ending at the port of 7 facing 9. This Hamiltonian path can be a DFS branch by always choosing the prescribed successor first. In zero-based positions the last vertex 29 has earlier neighbours 28, 27 and 16. The port of 9 facing 7 was the middle vertex of triangle 9. The two return edges give lengths 3 and 14, and together give length 13. The distributional inference in Lemma 3 is missing. The [later preprint](https://github.com/flouzzy/erdos-problems/blob/b020392af161e2dc1d80fd6cab8441e724c430d9/preprints/04-Erdos-Gyarfas/erdos_gyarfas_cycle_lengths.tex#L360-L364) acknowledges that the problem is open.

### A different problem number and a numerical positivity assertion

[Jason Emerick, Creizy Labs, JSP-000082](https://github.com/CreizyLabs/bounty_solves/blob/990e5189faaa0105e349cfe01402da63e3c041b9/papers/JSP-000082-Power-Of-Two-Cycles-Degree-Three.md) uses the wording of Erdős 64 under number 82. The [submission](https://github.com/TheJustinSunPrize/awards/pull/4548) closed unmerged. The text cites a result at sufficiently large average degree as resolving the degree-three question. [Liu and Montgomery](https://arxiv.org/abs/2010.15802) do not give that threshold. The numerical floor in Theorem 3.11 and the [corresponding declarations](https://github.com/CreizyLabs/bounty_solves/blob/990e5189faaa0105e349cfe01402da63e3c041b9/BountySolves/PowerOfTwoCycles.lean) give no inequality lower-bounding simple-cycle counts in all eligible graphs by that floor. Already for $k=2$, $`\lvert S\rvert=4`$, the floor is 32. The Cayley graph on the cyclic group of order five generated by all four nonzero elements is $K_5$. It has just 15 unoriented simple 4-cycles.

### Outstanding coverage gap

[Ziko's bilingual complete-proof deposit](https://zenodo.org/records/18008627) has a public title and an embargo date of 18 September 2027. I found no accessible full text in the checked sources. No verdict on its unseen proof follows from this audit.
