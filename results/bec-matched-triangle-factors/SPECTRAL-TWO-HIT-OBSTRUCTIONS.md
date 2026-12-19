# Strong target spectra do not imply the BEC two-hit tests

**Status:** Exact-degree obstruction constructions for sufficient hypotheses in the expanding-host method. They are not counterexamples to Bollobás–Eldridge–Catlin and do not assert a failure of packing. Direct written self-audit. No independent review, Lean, or priority claim.

The [two-hit method](https://github.com/1337isnot1337/solved-conjectures/blob/830de4be9dcebab8ea4454f222bca11c2ccc0a3e/research/bec-balanced-two-hit-without-local-clustering.md) uses three target assumptions: upper singleton counts, global lower two-hit counts, and robust lower two-hit counts on large cuts. A strong centered adjacency norm can replace the upper singleton assumption. The same cannot be inferred for either lower test, even for regular hosts at actual BEC degree-product equality.

## A regular host with a globally failing seed

Let a=b tend to infinity through even integers and let $`n=b^2+2b`$. Use the scales $`\gamma=\Theta(1/\log n)`$ and $`\ell=\lfloor\gamma b/8\rfloor`$ from the two-hit proof. Set aside a set S of size $`\ell`$. On $`W=V\setminus S`$ choose a b-regular graph $`F_0`$ with centered adjacency norm $`O(\sqrt{b\log n})`$. For example take b/2 random distinct unsigned steps in the cyclic group on W, excluding the possible involution and zero, and add both signs of each step. Each nontrivial eigenvalue is a sum of bounded cosines; the population mean contributes $`O(b/|W|)`$, sampling-without-replacement concentration and a union bound give the stated norm. This is the same standard spectral method as in the earlier circulant construction.

There is a matching of at least $`|W|/4`$ edges: the endpoints of a maximal matching cover all edges and contribute at most b incidences per endpoint. Choose $`\ell b/2`$ matching edges, possible since $`\ell b=o(n)`$. Remove them and assign their endpoints in disjoint groups of b to the vertices of S. Add all edges from a seed vertex to the endpoints assigned to it. This restores degree b at every affected W vertex and gives degree b to every vertex of S. Every vertex outside S has at most one neighbor in S, so S has no double-hit destination.

Let $`J_n`$ be the all-ones matrix and embed the constant matrix on W in the full space. Passing from the embedded $`(b/|W|)J_{|W|}`$ to $`(b/n)J_n`$ costs $`O(b\sqrt{\ell/n})`$ in operator norm: these are b times the projections onto the unit normalized W-indicator and the unit normalized full indicator. The symmetric adjacency matrix of the removed matching has norm at most one. The added seed-to-W matrix has norm $`\sqrt b`$, since its rectangular rows are disjoint indicators of size b. Hence the final centered norm is $`O(\sqrt{b\log n})`$, much smaller than $`b/(\log n)^K`$ for every fixed K.

## A regular host with a robust cut failure

Start now on all n vertices with a b-regular circulant $`F_0`$ of centered norm $`O(\sqrt{b\log n})`$. Let $`M=\lceil(\log n)^8\rceil`$, $`\eta=(\log n)^{-4}`$, and $`L=2M\ell`$. Choose a set S of size L for which every base vertex has at most $`C(\log n)^8`$ neighbors in S, for a fixed absolute C. A uniform set of this size has hypergeometric mean $`bL/n=O((\log n)^7)`$ per vertex, so the tail bound and a union bound give such a set. Choose any disjoint T with $`|T|=\lceil\eta n\rceil`$. Let W be the complement of $`S\cup T`$.

For every base edge st from S to T, do a switch with a still present base edge yz inside W: delete st,yz and add sy,tz. Choose both y,z outside the current neighborhoods of s and t and with previous donor usage below $`K_0=\lceil(\log n)^{10}\rceil`$. This is possible throughout. There are at most bL switches, and at each step the count of forbidden donor endpoints from overuse is at most $`2bL/K_0=o(n)`$. The neighborhoods forbid at most 2b further endpoints. There are at least $`bn/2-b(|S|+|T|)-bL=(1/2-o(1))bn`$ base donor edges still present before these endpoint exclusions, and only $`o(bn)`$ can touch the forbidden vertices. No switch creates a loop or parallel edge, degrees remain b, and no switch recreates an S-to-T edge. Thus the final graph has no edges from S to T.

Write $`A_0`$ for the original adjacency and $`P_S,P_T`$ for coordinate projections. The symmetric S-to-T deletion has norm at most

~~~math
2\|A_0-(b/n)J_n\| + 2b\sqrt{|S||T|}/n.
~~~

The removed donor graph has maximum degree at most $`K_0`$, and each of the two added bipartite graphs has one side of maximum degree at most b and the other of maximum degree at most $`K_0`$. Each added symmetric adjacency therefore has norm at most $`\sqrt{bK_0}`$, by the row and column sum bound on its rectangular matrix. In total the perturbation has norm $`O(\sqrt b(\log n)^5)`$: the rank-one term is $`O(\sqrt b(\log n)^{3/2})`$ at the chosen S and T sizes. Thus this host also has centered norm $`o(b/(\log n)^K)`$ for every fixed K.

Yet no exceptional set $`E_T`$ of size at most $`M\ell`$ can make the lower two-hit test true on T. The remaining $`S\setminus E_T`$ contains an $`\ell`$-set Y, and the number of vertices of T with two neighbors in Y is zero. This directly violates the cut condition, rather than just the sufficient disjoint-witness estimate used to prove it in random graphs.

## A stronger lift obstruction: exceptional budget nearly n

There is also a construction ruling out **any sublinear exceptional budget**, not just the particular $`M\ell`$ bound. Again let a=b be even and $`n=b(b+2)`$. Partition into $`q=b+2`$ groups of size b. On group indices take $`G=K_q`$ minus a perfect matching, a b-regular graph. For each base edge choose an independent uniform perfect matching between its two groups; use no other edges. The lifted graph F is b-regular. Each vertex has at most one neighbor in any group. Therefore every seed Y of size $`\ell`$ contained in one group has no double-hit destination anywhere. For any cut T, avoiding all these failing seeds requires

~~~math
|E_T|\ge n-|T|-q(\ell-1),
~~~

because each group may retain at most $`\ell-1`$ vertices outside $`T\cup E_T`$. At $`|T|=\lceil n/(\log n)^4\rceil`$ the lower bound is $`(1-o(1))n`$.

The mean adjacency is $`A_G\otimes(J_b/b)`$. Since $`A_G=J_q-I_q-P`$, with P the perfect-matching permutation, its nontrivial operator norm is at most two. Thus

~~~math
\left\|A_G\otimes(J_b/b)-(b/n)J_n\right\|\le2.
~~~

For each base edge the symmetric centered random block has off-diagonal rectangular part $`U-J_b/b`$, where U is a uniform permutation matrix. Its operator norm is at most one, because it is zero on the constant vector and an isometry on its orthogonal complement. Its square has diagonal blocks $`I_b-J_b/b`$ at the two incident groups and is zero elsewhere. The sum of these squares is bounded by b times the full identity, exactly, since each group has b incident base edges. [Tropp's matrix Bernstein inequality](https://arxiv.org/abs/1004.4389) and independence now give $`\|A_F-(b/n)J_n\|=O(\sqrt{b\log n})`$ with high probability. This is again smaller than $`b/(\log n)^K`$ for every fixed K. Consequently the strong norm assumption cannot supply even a cut condition allowing a much larger sublinear exceptional set. This is a host-hypothesis obstruction, not a nonpacking example.

## Scope and audit

All constructions have target degree exactly b. With an a-regular source and $`a=b`$, the global BEC degree product is attained exactly. These are failures of host hypotheses, not failures of the conjecture. They can even have small local neighborhood edge density: the same operator bound gives at most $`b^3/n+o(b^2)`$ ordered adjacency incidences on any neighborhood of size b. The work therefore isolates lower small-set incidence information not captured by strong upper or quadratic tests. The switch argument was checked for preservation of simplicity, degrees, load bounds and each spectral error. The source comparison is [Kim–Liu v1](https://arxiv.org/html/2612.10346v1), with related classical spectral input [Alon–Roichman](https://doi.org/10.1002/rsa.3240050203). No priority claim is made.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/fb79dcc0998d18c3bfccf826c9c6a1e2c5aa6036/research/bec-spectral-two-hit-obstructions.md). See the [spectral-host packing theorem](EXACT-SPECTRAL-HOSTS.md), which covers the random matching lift in its exact-degree regime.
