# Simultaneous frugal labels for densely linked red pieces

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [linked-piece palette setting](https://github.com/1337isnot1337/solved-conjectures/blob/ebe34d6bf674e197ec5853e508bff8a22ee7bca8/research/bec-linked-pieces-frugal-palette.md): red and blue have order $`Ls`$, with $`L\ge s+2`$ and red maximum degree at most s. Blue has a supplied partition into clusters of size s and maximum external degree d. Partition red into pieces of sizes $`n_i`$, take a proper equitable L-coloring in each piece, and keep the two class-size buckets and their cyclically reserved global label sets. Write $`m_K`$ for the size of the label set $`I_K`$ of a local class K. Distinct local classes K and D are adjacent in the class-conflict graph if they lie in different pieces and some red edge joins them.

The following simultaneous test replaces the ordered Hall test; it does not require a piece order for eliminating conflicts. For every local class K require

~~~math
\sum_{D\sim K}\frac{|I_K\cap I_D|}{m_Km_D}\le 1/32 .
~~~

For every bucket W and its label $`\ell`$ require

~~~math
\frac1{|W|}\sum_{K\in W}\ \sum_{\substack{D\sim K\\\ell\in I_D}}\frac1{m_D}\le 1/32 .
~~~

Empty buckets have no test. Then red admits a proper equitable palette with L classes of size s and frugality at most

~~~math
t=\max_u\sum_j\min(\lceil n_j/L\rceil,|N_R(u)\cap V_j|).
~~~

Thus $`4e dt<s`$ suffices for packing by the [equitable-frugal bridge](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md), without a blue quotient or per-interface assumption.

## Product of bucket permutations

Assign the local classes to their reserved labels by independent uniform bijections, one for each nonempty bucket. For adjacent classes K,D and every common label $`\ell\in I_K\cap I_D`$, the bad event fixes two assignments, namely K and D both receive $`\ell`$. The two assignments belong to different independent permutations. Its probability is $`p=1/(m_Km_D)`$. If several red edges give the same adjacent class pair, they require the same event and are counted once.

Use the canonical negative dependency graph for a product of bijections, as in the [canonical filler argument](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning) and the [Lu–Székely local lemma](https://doi.org/10.37236/981). We may include every event sharing a row or a column in one of the permutations. The two displayed tests bound the probability sum at any row (a local class) and column (a particular bucket and its reserved label). An event has two of each, so the sum of neighboring event weights with weights $`x=2p`$ is at most $`8/32=1/4`$. Also every positive event has $`p\le1/32`$ by a row test, so $`x<1`$. The product of neighbor factors $`1-x`$ is at least $`1-1/4`$, which certifies the asymmetric lopsided local lemma. Avoidance of all events gives a proper global coloring. Label multiplicities remain exactly s by the unchanged cyclic reservations. The same piecewise neighbor count as in the ordered construction proves the stated frugality.

When all piece orders are divisible by L, each piece has only one bucket, with all L labels. If every local class meets at most $`L/32`$ other local classes by red cross edges, the row test holds; averaging the row bound over a bucket gives the column test. This condition can hold with a complete quotient of pieces.

## A complete red quotient at equality

Take sufficiently large even s and $`L=s+2`$. Use s red pieces of size L. For each pair of distinct pieces choose three distinct roles in each piece: one center and two leaves. A vertex can participate in at most three pairs: in any piece enumerate its s minus one other pieces, run through three consecutive roles per neighbor cyclically modulo L, and use the assigned vertices. For each pair connect each center to the two opposite leaves. This gives exactly four edges per quotient pair, including a vertex of cross-degree two on each side, and light external degree at most six per vertex.

On the red piece quotient choose a perfect matching. For each matched pair add $`h=\lfloor s/128\rfloor`$ disjoint shift matchings between the two pieces, avoiding the four edges already prescribed on that pair. There are L possible shifts, at most four containing a prescribed edge, so this is feasible. Each such interface has $`Lh+4`$ edges. Let $`D_*`$ be the largest resulting red external degree; it is at most $`h+6`$. In each piece add a connected internal circulant of degree $`s-D_*`$. Since L is even, use pairs of consecutive opposite shifts and, when required, the antipodal shift to make this degree. For sufficiently large s the degree is at least two and below L, so the circulant contains a spanning cycle. The whole red graph is connected, and its actual maximum degree is exactly s.

Local classes in each piece are singletons. Their external degrees are at most $`h+6<L/32`$ for large s, so the simultaneous tests hold. Each red vertex meets at most three other pieces through the light edges and one extra piece through the added matchings. Hence $`t\le5`$. In contrast, no piece order passes the previous Hall tests with this decomposition: in its last piece, the E count is at least $`4(s-1)`$, and the previous-side column upper bound B is at least $`2(s-1)`$, since each earlier piece has a center with two neighbors in the last piece. Both exceed L for large s. This is failure of the earlier certificate, not nonexistence of a coloring by other means.

For blue take L clusters, each of size s, with even external degree $`d=2\lfloor s/200\rfloor`$. Use a d-regular circulant on the clusters, a perfect matching on each quotient edge, and a circulant of degree $`s-d`$ inside each cluster. Blue has actual degree s and linear external and quotient degrees. The frugality bound gives $`4e dt<s`$, and $`(s+1)^2=Ls+1`$. Both input degree caps grow at exact BEC equality.

## Audit and sources

The balancing and passage from a frugal palette to a packing are prior steps in the cited bridge. The new step is the simultaneous row/column load test on the class-conflict graph, independent of an elimination order. Checked the common-label count, bucket-specific columns, lopsided event weights, and all degree and role-sharing counts in the exact family. The supplied red pieces and blue clusters are substantive restrictions. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed-slack and bounded-actual-degree results; Kun's announced large-order exact proof has not been verified in manuscript form. No priority claim.

## Strong-coloring comparison (13 December 2026)

For singleton classes in pieces of size L, the palette problem is strong coloring of the red cross-edge graph with respect to its piece partition. The low-cross-degree example above also follows from [Haxell's general strong-coloring theorem](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-strong-chromatic-number/943BC5E191E2E3ED8624880CA2962604), combined with the same frugal packing bridge. Its separation is between the specific certificates compared above, not a claim of novelty against the strong-coloring literature. The nonuniform bucket and constrained-prefix tests are stated separately. For a higher-cross-degree example not implied by that maximum-degree guarantee, see the [compressed-prefix proof](https://github.com/1337isnot1337/solved-conjectures/blob/a3a07960cff55e40927b7459b9dbe75fe1c56b44/research/bec-compressed-prefix-palettes.md).
