# Equitable frugal palettes for linked red pieces

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Let red and blue have order $`Ls`$, with $`L\ge s+2`$ and red maximum degree at most s. Blue has a supplied partition into clusters of size s, and maximum external degree d. There is no blue quotient or per-interface restriction. Use an ordered partition of red into nonempty pieces $`V_1,\ldots,V_m`$. Let $`n_i=La_i+b_i`$, where $`0\le b_i<L`$, and let $`t_i=\lceil n_i/L\rceil`$.

In each piece choose a proper equitable L-coloring of its induced graph, which exists by [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619). Group its local classes by size: one bucket has $`b_i`$ classes of size $`a_i+1`$, and the other has $`L-b_i`$ classes of size $`a_i`$. Empty buckets may be ignored. For a bucket of m classes in piece i, let U be their union, and let P be the union of earlier pieces. Define three quantities:

- E is the number of red edges between U and P.
- A is the maximum, over local classes in the bucket, of the number of red edges from that class to P.
- B is the sum over $`j<i`$ of $`\min(e_R(V_j,U),t_j\Delta_R(V_j,U))`$, where $`\Delta_R(V_j,U)`$ is the largest number of neighbors in U of a *single vertex of* $`V_j`$.

Require that for every nonempty bucket either $`E<m`$ or $`A+B\le m`$. Then there is a proper equitable red palette with L classes of size s and frugality at most

~~~math
t=\max_u\sum_j\min(t_j,|N_R(u)\cap V_j|).
~~~

Consequently $`4e dt<s`$ suffices for packing by the [equitable-frugal bridge](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md). The red graph can be connected and every linked pair of pieces can have quadratically many cross edges.

## Balanced label reservations

Reserve labels for the larger bucket of each piece by taking the next $`b_i`$ labels in a fixed cyclic traversal of all L labels; reserve the remaining labels for its other bucket. The traversal never selects the same label twice within a piece. Since $`\sum_i n_i=Ls`$, the sum of the $`b_i`$ is divisible by L. Every label therefore gets the same number of larger-class reservations. Any independent matching of classes to their labels within each reserved bucket gives exactly s vertices per global label once all pieces have been processed.

## Hall's condition inside each reservation

Process pieces in order. For the current bucket, a row is a local class and a column is one of its reserved labels. Forbid an entry if some vertex of the class has a red neighbor already assigned that label. Any prospective forbidden entry has a witnessing red edge from U to P, and each such edge can witness only one entry. Thus the total number of forbidden entries is at most E and each row has at most A. For a fixed column, each earlier piece has at most $`t_j`$ vertices of the specified label, so the number of forbidden rows witnessed by that piece is at most $`\min(e_R(V_j,U),t_j\Delta_R(V_j,U))`$. Summing over earlier pieces bounds every column by B.

If Hall fails on q rows, those rows have no allowed entries in at least $`m-q+1`$ columns. This forbids at least $`q(m-q+1)\ge m`$ entries, impossible when $`E<m`$. Alternatively every row has at least $`m-A`$ allowed columns, so Hall can fail only on $`q>m-A`$ rows. A column outside their neighborhood would then have more than $`m-A\ge B`$ forbidden entries, again impossible. The two buckets use disjoint labels, and different local classes already have different labels, so this completes the greedy booking preserving properness.

For any red vertex u and a global label, piece $`V_j`$ contributes at most $`t_j`$ neighbors of that label and in any case no more than $`|N_R(u)\cap V_j|`$. This proves the displayed frugality bound, including for neighbors across the pieces. The cited red/blue palette bridge needs no constraint on the quotient or the degree into a particular blue cluster: after assigning entire palette classes to clusters, the two pin event probability is $`1/s^2`$, and both red and blue endpoints have at most $`tds`$ incident bad events. The canonical lopsided local lemma gives the stated condition.

## A connected exact-threshold family

Let s be sufficiently large and even, and take $`L=s+2`$. Split the red graph into s pieces of size L, and choose any connected cubic simple quotient on the pieces. Set $`h=2\lfloor s/16\rfloor`$. Each piece is a connected circulant of degree $`s-3h`$, using consecutive positive and negative shifts on its L vertices. Each quotient edge is realized by h distinct cyclic shifts between its two equal pieces, giving an h-regular simple bipartite interface. The two sides of each interface are fixed distinct pieces, so edges on different interfaces cannot coincide. Every red vertex has degree exactly s and the whole graph is connected. Each actual interface has $`Lh=\Theta(s^2)`$ edges.

Each piece has one bucket with L singleton classes. In any order A and B are both at most $`3h`$: each piece has at most three earlier neighbors, and each earlier neighbor contributes at most one vertex of a fixed label. Thus $`A+B\le6h\le L`$. Every vertex sees only its own piece and its three neighbors, so $`t\le4`$. This allows dense red interfaces where counting all previous edges would not certify Hall.

For blue, take L clusters of size s. Use an even $`d=2\lfloor s/200\rfloor`$, a d-regular circulant quotient on the L clusters, and one perfect matching on each quotient edge. Inside each cluster use a circulant of degree $`s-d`$. Every blue vertex has degree exactly s and external degree d. The inequality $`4e dt<s`$ holds since $`t\le4`$ and $`d\le s/100`$. Both degree caps grow and $`(s+1)^2=Ls+1`$. The earlier small-component hypothesis fails on red, and the blue quotient has linear degree with s edges per nonempty interface. The example separates sufficient conditions, not packability.

## Audit and source scope

The cyclic balancing and palette packing bridge are taken from the cited earlier result; the new step is the independent Hall check of the two size buckets across actual red edges. Checked the single-edge-to-entry count, the previous-side column cap, and regularity and connectedness of the equality example. The earlier [linked-island construction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7615144252) imposes a linear edge budget on previous seed pieces and uses different bulk conditions. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) give fixed-relative-slack and bounded-actual-degree results; a manuscript for Kun's announced large-order exact proof has not been verified. No priority claim is made.
