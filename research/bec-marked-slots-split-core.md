# Keep marked clique neighborhoods out of half of each core cluster

**Status:** Exact-threshold structural partial for Bollobás–Eldridge–Catlin. Written self-audit, no independent review or Lean certification. No unrestricted resolution or priority claim.

Retain the size, smooth-core, mutually anticomplete booked-clique, and red degree hypotheses of the [attached prebooking theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6b8013438204438c581521f1c95c1efce2920b1c/research/bec-prebooked-clique-core-attachments.md). Retain its original unmodified reserve size and width and final buffer-load bounds. Set aside any marked set M of booked blue slots. For each core cluster C, assume:

- At most $p/32$ marked slots have a neighbor in C.
- At least $\lfloor w/2\rfloor$ slots of C have no marked neighbor.

Use only unmarked clique slots for the light-edge restrictions. A light slot may have at most $k_E$ neighbors in any core cluster, where $1\le k_E\le s/(4096\log s)$. For every booked clique A and core cluster C, the number of light edges between A and C divided by the full order of A is at most $1/2048$. Every core slot has at most $p/2048$ light neighbors in the booked cliques.

Then the graphs pack. In particular the conclusion does not charge the full red neighborhoods of marked preimages against the reserve size, nor does it require isolated blue slots.

## Proof

Fix the disjoint independent red subsets for the cliques by equitable coloring. Randomize their bijections as in the attached prebooking theorem, counting only light edges. For any unbooked red vertex and any core cluster, let X count the light edges into the cluster from the images of booked red neighbors. The same product expansion for weighted sampling gives $\mathbb E\exp(X/k_E)\le\exp((e-1)s/(2048k_E))$. With $w\ge3s/4$, the probability of $X\ge w/256$ is at most $\exp(-s/(512k_E))\le s^{-8}$. The union bound over at most $L^2s$ tests fixes a booking with every light row bound.

Sample the full ordinary reserve, create frugal independent red classes, and choose their layout against the core exactly as in the earlier theorem. In the unsplit uniform core permutations, the sum of probabilities of core-core bad events at any endpoint is at most $1/96$. Include single-assignment light collisions. Their probability sum is at most $1/256$ at a red row by the booking, and also at most $1/256$ at a blue column since
~~~math
\frac{(p/2048)(5s/p)}{w}\le\frac{20}{6144}\le\frac1{256}.
~~~

For each core cluster C, choose a set of exactly $\lfloor w/2\rfloor$ blue slots with no marked neighbor. In the matched red class, tag every red vertex adjacent to any booked preimage of a marked slot that has a neighbor in C. The total tagged is at most $(p/32)(5s/p)=5s/32$. For large s, this is below $\lfloor w/2\rfloor$. Put the tagged vertices into a red subpart of exactly this size, padding it arbitrarily. Pair this subpart to the chosen safe slots and pair the complementary red and blue subparts to one another.

Choose all subpart bijections uniformly and independently. Marked clique-to-core conflicts are impossible: any red vertex that could incur one is sent to a slot with no marked neighbor. A remaining one-assignment event is either impossible or has probability at most three times its original probability. A remaining two-assignment core-core event is either impossible or uses distinct core clusters, since every original red class is independent. Its probability is at most $9/2$ times its original probability for sufficiently large s, by squaring the bound $w/\lfloor w/2\rfloor$. The new event probability sum at every endpoint is thus at most
~~~math
\frac{9}{2\cdot96}+\frac{3}{256}=\frac{15}{256}<\frac1{16}.
~~~
Apply the same [canonical permutation local lemma](https://doi.org/10.37236/981) to the product of subpart permutations. Each event has at most four endpoints, so the sum of neighboring weights, with weights twice the event probabilities, is at most $1/2$. The lemma gives all required core placements. The final buffer calculation is unchanged; its cross-conflict bound works for any fixed packing of the core and clique slots.

## Example beyond the forced-reserve capacity test

For large s set $L=s+2$, let h be an integer asymptotic to a sufficiently large fixed multiple of $\sqrt{s}\log s$, and set $w=s-h$. Use $L$ complete core clusters. Set $d=\lfloor w/2\rfloor$, $c=s-d+1$, and take $m=\lfloor 3Lh/(4c)\rfloor$ booked cliques of order c. Mark one slot in each and join it to d different slots in a distinct core cluster. The centers have blue degree s; any core slot has degree at most w. There are no light edges. Put a cycle power of degree at most $s/1000$ and at least two on the remaining $Q=Lh-mc$ buffer slots. Optionally add one edge from that buffer to an untouched core cluster. The resulting graph has no isolated slots and blue maximum degree s. For red maximum degree s, the degree product is exactly $(s+1)^2=Ls+1$.

Here $Q/(Lh)\to1/4$, $ms/(Lh)\to3/2$, and the ordinary effective width is asymptotic to $h/4$. The new local conditions hold, the width can be made large enough by the constant in h, and the buffer load is asymptotically at most $1/1000$. The [forced-reserve theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2e50917b20c49d5877e727e956263f012fd8067c/research/bec-prebooked-heavy-core-slots.md) needs $ms<Q$ or enough isolated blue slots, so neither of its stated tests certifies this decomposition. This is a separation of sufficient tests only.

## Direct audit and source limits

Checked the rounded subpart capacities, the distinct-cluster denominator for every two-assignment event, the unchanged probability-one avoidance of marked collisions, and the unmodified buffer parameters. The retained inequalities are exact at growing-degree examples, unlike the fixed-degree results of [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) or the fixed-slack asymptotic result of Kim–Liu. A checkable written proof of Kun's exact large-order announcement was not verified. The construction still requires a supplied smooth core and a common safe set in each core cluster.
