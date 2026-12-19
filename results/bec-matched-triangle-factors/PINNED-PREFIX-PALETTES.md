# Pinned-prefix frugal labels for linked red pieces

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution or priority claim.

Use the red-piece equitable class buckets, cyclic label reservations, and blue clusters of the [ordered Hall construction](LINKED-FRUGAL-PALETTES.md). Select a set of whole pieces as a prefix. Fix any proper assignment of their local classes to the reserved labels, for example by applying the ordered Hall tests just within the prefix. No condition on the tail is needed in this first step. Keep the original reservations across both parts.

On the remaining pieces use the [simultaneous label test](SIMULTANEOUS-FRUGAL-PALETTES.md) with the following unary charges. A tail class K in a bucket of size $`m_K`$ has a forbidden-label set $`F_K`$: the reserved labels for K that already occur on a prefix neighbor of some vertex of K. Add $`|F_K|/m_K`$ to K's row probability sum. At a column $`(W,\ell)`$ of a tail bucket W add

~~~math
\frac{|\{K\in W:\ell\in F_K\}|}{|W|}.
~~~

The binary contributions in both tests now count only edges with both pieces in the tail. Require that each combined row and column sum is at most $`1/32`$. Then there is a proper equitable red palette at the same frugality bound as before, and the [packing bridge](EQUITABLE-FRUGAL-PALETTES.md) gives BEC packing if $`4e dt<s`$.

## Unary and binary conflicts in one product

Independently permute the tail buckets. A forbidden label for K is a one-assignment bad event of probability $`1/m_K`$. Tail-tail collisions retain their two-assignment events. The canonical product-permutation dependency graph applies to both event sizes together, since each event specifies distinct assignments in its participating permutations. Both kinds interact only through shared rows or columns in this chosen dependency supergraph. A binary event uses at most four endpoints and a unary event at most two. Taking each event weight to be twice its probability, the sum of weights of neighbors is at most $`8/32=1/4`$ for either kind, and every event weight is less than one by an endpoint bound. The lopsided local lemma then avoids all conflicts. Prefix legality was checked before this step; tail legality and cross legality now both hold. The original reservations still force class sizes s, and the frugality proof is unchanged because it uses only local class sizes.

## An equality case outside both earlier certificates

Use the complete piece quotient and four light edges per pair from the [simultaneous-label example](SIMULTANEOUS-FRUGAL-PALETTES.md#a-complete-red-quotient-at-equality). Thus s is sufficiently large and even, $`L=s+2`$, and there are s red pieces of size L. In every pair of pieces each side has a center with two neighbors opposite; each vertex participates in at most three light interfaces and has light external degree at most six.

Choose an even prefix size $`q=2\lfloor s/256\rfloor`$. Add a perfect matching of heavy interfaces within the prefix and a separate perfect matching of heavy interfaces within the tail. In each heavy prefix pair add $`h_P=\lfloor s/4\rfloor`$ disjoint shift matchings avoiding its four light edges. In each heavy tail pair add $`h_T=\lfloor s/128\rfloor`$ similarly. There are no added heavy edges between prefix and tail. As before, write $`D_*`$ for the maximum total external red degree, at most $`h_P+6`$, and put inside each piece a connected circulant of degree $`s-D_*`$. The red maximum degree is exactly s, and the red graph is connected. Every vertex meets at most four other pieces, hence the palette frugality is at most five. The blue graph and its linear external degree $`d=2\lfloor s/200\rfloor`$ are the same as in the cited example, so both actual maximum degrees equal s and the BEC degree-product bound holds at equality.

- **Prefix:** All local classes are singletons. Within the prefix, the ordered-Hall row bound is at most $`h_P+6`$, and the column bound from previous pieces is at most $`h_P+2(q-1)`$. Their sum is less than L for sufficiently large s. This pins the entire prefix properly with the existing reservations.
- **Tail:** Each row and column receives binary contribution at most $`(h_T+6)/L`$. A tail row has at most six prefix neighbors, so its unary contribution is at most $`6/L`$. At any tail column the given label occurs once in each prefix piece, and that vertex sends at most two light edges into the tail piece. Thus the unary column contribution is at most $`2q/L`$. Both combined bounds are below $`1/32`$ for large s, since their limiting maximum is $`1/128+1/64`$.
- **Neither earlier test certifies the whole example:** Any full ordered-Hall sequence fails at its last piece: its E and B counts are at least $`4(s-1)`$ and $`2(s-1)`$ respectively, both larger than L. The full simultaneous test fails a prefix row because its binary probability sum is at least $`h_P/L`$, exceeding $`1/32`$. The hybrid proof does certify packing. These are failures of the old numerical certificates, not nonpackability claims.

## Audit and attribution

Checked the fixed-prefix partition, the probability of a unary conflict, duplicate forbidden labels, and both row and column charges. The equitable reservations, named Hall certificate and canonical permutation local lemma are earlier inputs. The complete quotient, quadratic interfaces on both sides of the prefix split, and exact degree product distinguish this family from either previous certificate alone. The supplied red pieces and blue clusters are still restrictions. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed slack and bounded actual degree results; a full manuscript for Kun's large-order exact announcement remains unverified. No priority claim.

## Strong-coloring comparison (13 December 2026)

For singleton classes in pieces of size L, the palette problem is strong coloring of the red cross-edge graph with respect to its piece partition. The low-cross-degree example above also follows from [Haxell's general strong-coloring theorem](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-strong-chromatic-number/943BC5E191E2E3ED8624880CA2962604), combined with the same frugal packing bridge. Its separation is between the specific certificates compared above, not a claim of novelty against the strong-coloring literature. The nonuniform bucket and constrained-prefix tests are stated separately. For a higher-cross-degree example not implied by that maximum-degree guarantee, see the [compressed-prefix proof](COMPRESSED-PREFIX-PALETTES.md).
