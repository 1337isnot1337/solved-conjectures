# Bollobás–Eldridge–Catlin: recognize small near-clique pieces from neighborhood defects

**Status:** Proved an exact BEC subcase stated only in terms of the input neighborhoods and degrees, without a supplied partition or piece count. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix $`0\le\rho<1/2`$ and set $`\eta=(1-2\rho)/5`$ and $`\alpha=\eta/2`$. In a graph of cap-plus-one A, suppose every closed neighborhood has size at least $`(1-\alpha)A`$, and the open neighborhood of every vertex is missing at most $`\rho A`$ unordered pairs. For sufficiently large A, this graph has a canonical partition into pieces of order at most A, each of order at least $`A/2`$, with a constant bound (depending only on ρ) on exterior degree.

Consequently if both graphs satisfy these hypotheses at their respective caps plus one A and B, with A,B sufficiently large and $`AB\le n+1`$, then they pack at the exact BEC bound. No assumption on the number of pieces is needed.

## Strong edge components

Call an edge uv strong when the intersection of its endpoints' **closed** neighborhoods has size at least $`(1-\eta)A`$. For fixed u, summing $`|N[u]\setminus N[v]|`$ over its ordinary neighbors v counts each missing pair inside $`N(u)`$ twice. Indeed u and v themselves are both in the closed-neighborhood intersection. Each nonstrong neighbor contributes more than $`(\eta-\alpha)A`$ to that sum. Thus the degree of nonstrong incident edges is at most $`b=\lceil2\rho/(\eta-\alpha)\rceil`$.

Along a strong edge the one-direction difference of the closed neighborhoods is at most $`\eta A`$, since both sizes are at most A. Along a path of three strong edges, the endpoints therefore have closed-neighborhood intersection at least $`(1-\alpha-3\eta)A`$. Removing the endpoints and neighbors not strong to either endpoint leaves at least $`(1-\alpha-3\eta)A-2-2b`$ common strong neighbors, which is positive for sufficiently large A. A shortest strong path cannot have length three or more, as its initial length-three subpath could be replaced by a length-two path. Every strong component has diameter at most two. Its order is at least $`(1-\alpha)A-b\ge A/2`$, and every ordinary exterior edge is nonstrong.

## Missing-pair charging bounds the piece order

Let C be such a component of order m. Any nonedge uv inside C has a strong path of length at most two joining the endpoints. Therefore it has at least

~~~math
(1-\alpha-2\eta)A-2b
~~~

common strong neighbors, all in C. Here u,v themselves are not in their closed-neighborhood intersection because they are nonadjacent. Charge this nonedge to each of those witnesses. Every witness w in C is charged at most $`\rho A`$ times, the number of missing pairs inside its neighborhood. Since $`1-\alpha-2\eta>2\rho`$, the displayed witness bound exceeds $`2\rho A`$ for sufficiently large A.

If $`m>A`$, then C contains at least $`m(m-A)/2\ge m/2`$ nonedges by the cap $`A-1`$. The witness count would be strictly greater than $`m\rho A`$, exceeding the total available charges. Thus $`m\le A`$. This is an integer-size conclusion, not just an asymptotic almost-clique bound.

Apply this construction to both inputs. The [simple-grid packing theorem](TWO-SIDED-SPARSE-INTERFACES.md) needs only that each piece order lie between a constant fraction of the degree cap and the cap plus one, and that each exterior maximum degree be a sufficiently small fraction of its own cap. Here this follows from the piece-order bound and the constant b. This proves the packing statement.

## Location of the recognition threshold

At $`\rho=1/2`$ the partition conclusion itself can fail. For odd A, take $`K_{A+1}`$ minus a perfect matching. The graph is (A−1)-regular; every open neighborhood has exactly $`(A-1)/2`$ missing pairs. Any partition into pieces of order at most A splits the component, so one piece meeting it has at most (A+1)/2 of its vertices. A vertex in that piece then has at least (A−1)/2 exterior neighbors. Thus the sharpness example concerns **recognition of cap-sized sparse-interface pieces**, not nonpacking at the BEC bound.

**Attribution.** The strong-edge viewpoint is related to [Harris–Schneider–Su's almost-clique decomposition](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf). Here the additional missing-pair charging gives the exact cap-sized upper bound needed for packing. BEC is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin; compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the unrestricted asymptotic result and exact bounded-cap regime. A targeted primary-source check did not establish priority or an unrestricted exact resolution.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/fb8c40b7d84231953e56657b808025eeed291f8e/research/bec-near-clique-recognition.md). [Audit](AUDIT.md#mixed-axes-and-recognizable-partitions).
