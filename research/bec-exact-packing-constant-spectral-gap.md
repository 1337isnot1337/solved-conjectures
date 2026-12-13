# Exact BEC packing with a fixed spectral error fraction

**Status:** A deterministic exact-product BEC theorem for a larger spectral host class. A fixed sufficiently small fraction of the target degree cap is allowed as centered adjacency error. The proof fixes a constant fraction of placements; no separate local sparsity, codegree, or lower cut hypothesis is needed. Direct written self-audit only, without independent mathematical review, Lean verification, external refereeing, or a priority claim. This is not unrestricted Bollobás–Eldridge–Catlin.

## Theorem

There is an absolute constant c>0 with the following property for all sufficiently large n. Let H and F have order n and maximum degrees at most a and b, respectively, with

~~~math
(\log n)^6\le a\le b,\qquad n/2\le ab,\qquad (a+1)(b+1)\le n+1.
~~~

If the adjacency matrix of F satisfies $`\|A_F-(b/n)J\|\le cb`$, then H and F pack. Here c is absolute, not a sequence tending to zero. The [earlier spectral theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md) used logarithmic fixing and the stronger norm hypothesis $`o(b/(\log n)^4)`$.

## A simultaneous bound on high conflict degrees

Augment the source within cap a as before, so at least half its rows have degree at least a/2. For a uniform tentative bijection $`\phi`$, let C be its conflict graph. Define

~~~math
K(\phi)=\max_{x\in V(H),\,u\in V(F)}
 |N_H(x)\cap\phi^{-1}(N_F(u))|.
~~~

For fixed x,u the count is hypergeometric with mean at most one. Thus for integer $`t\ge\mathrm e^2`$ the tail of K is at most $`n^2\exp(-t)`$ by the union bound and the factorial-moment estimate. In particular, for $`p=\lceil4\log n\rceil`$, the scalar $`L^{2p}`$ norm of $`1+K`$ is $`O(\log n)`$: subtract $`2\log n+O(1)`$ and compare the positive tail with a rate-one exponential variable.

Choose a sufficiently large fixed integer $`D_0`$. Let B denote vertices whose degree in C is above $`D_0`$. We claim that with probability tending to one, all tests of the following kinds have at most a prescribed small constant fraction of their degree cap in B:
* a source neighborhood of size at most a;
* the preimage of a target neighborhood of size at most b;
* all source vertices.

Here the cap is a, b, or n respectively. The prescribed fraction $`\xi`$ can be a sufficiently small fixed multiple of $`(D_0+1)^{-4}`$, chosen with the constants for the remainder of the proof.

For a fixed source set S write $`f(\phi)=|S\cap B|`$. For a fixed target set T instead write $`f(\phi)=|\phi^{-1}(T)\cap B|`$. In either case its expectation is at most $`\theta`$ times the cardinality of the tested set, with $`\theta=(\mathrm e/(D_0+1))^{D_0+1}`$. For a source vertex condition on its image; its C-degree is hypergeometric with mean at most $`ab/(n-1)\le1`$. For a target vertex condition on its preimage and apply the same bound.

Use the transposition chain with rate $`1/n`$ per unordered pair, of Poincaré constant one by [Kim–Liu, Lemma 12.4](https://arxiv.org/html/2612.10346v1). At a given $`\phi`$, a swap of the images of y,z can affect C-degrees only at y,z and at vertices in one of four sets $`N_H(y')\cap\phi^{-1}(N_F(\phi(z')))`$ with $`y',z'\in\{y,z\}`$. Thus at most $`2+4K`$ degrees can change. For each fixed vertex v, the number of swaps that can change its C-degree is at most $`O(n(K+1))`$: a swap might involve v itself, involve one of its at most K current C-neighbors, or have one source vertex in $`N_H(v)`$ and the other mapped to $`N_F(\phi(v))`$, giving at most ab further pairs. For a target test, membership of its current inverse set can additionally change only when a swap touches that inverse set, and only at the swapped endpoints. These observations, summing over v in the fixed source set or the current inverse target set, give the scalar carré du champ bound

~~~math
\Gamma(f)(\phi)\le C\,m_0(1+K(\phi))^2
~~~

where $`m_0`$ is the size of the tested set. Indeed each increment has magnitude at most $`O(K+1)`$, and the sum of its magnitudes is bounded by the summed number of affected test members, at most $`O(n m_0(K+1))`$ before the jump-rate factor. The bound also holds for the total test.

[Huang–Tropp, Theorem 7.1](https://tropp.caltech.edu/papers/HT21-Poincare-Inequalities.pdf) with integer p gives

~~~math
\|f-\mathbb E f\|_{2p}\le \sqrt{2}\,p
 \left(\mathbb E\Gamma(f)^p\right)^{1/(2p)}
 =O(\sqrt{m_0}(\log n)^2).
~~~

A deviation of twice its bound has probability at most $`2^{-2p}`$. The union bound over all $`2n+1`$ tests succeeds. These deviations are $`o(a)`$, $`o(b)`$ and $`o(n)`$ according to the test cap, because $`a\ge(\log n)^6`$. Choose $`D_0`$ so that $`\theta`$ is smaller than half the prescribed $`\xi`$. This proves the simultaneous claim without assuming that C itself has bounded maximum degree.

## Fixing a constant fraction

Call source and target vertices high above half their respective caps. The norm assumption shows that the number of low target columns is at most $`4c^2n`$, by applying $`A_F-(b/n)J`$ to the all-ones vector. In a high target neighborhood of size k, the oriented internal edge count is at most $`(b/n)k^2+cbk`$, so its density is at most one half for sufficiently small c and large n.

Use the good-cell matrix of the [spectral packing proof](https://github.com/1337isnot1337/solved-conjectures/blob/efe8377640a62981e6752f0d66afbc0547d22d84/research/bec-exact-packing-spectral-hosts.md). A high-high cell is good when exactly two neighbors of its source row are mapped into the target neighborhood, with nonadjacent images. Its probability is uniformly bounded below by an absolute constant $`p_0>0`$, because the hypergeometric exactly-two term has bounded mean above and away from zero, and a uniform pair in a high target neighborhood is a nonedge with probability at least one half. The same row and column exposures as in that proof give linearly many good cells at every high vertex with high probability. Also the same transposition increment supports and [Huang–Tropp matrix concentration](https://tropp.caltech.edu/papers/HT21-Poincare-Inequalities.pdf), Theorem 2.7, give

~~~math
\|G_\phi-\mathbb E G_\phi\|=O(\sqrt{nb}\log n)=o(n)
~~~

with high probability. This bound uses only the supports in the neighborhood rectangles, not an upper bound on degrees in C. Keep these events and the simultaneous B bounds from above on one tentative map.

Discard all good cells having a contributor in B. This loses at most $`\xi ab\le\xi n`$ cells in each row or column, by the neighborhood tests. On the whole matrix it loses at most $`|B|ab\le\xi n^2`$ cells. On the induced graph $`C[V(H)\setminus B]`$ of degree at most $`D_0`$, select local priority minima and thin them independently to conditional marginal

~~~math
\gamma=1/[2(D_0+1)].
~~~

Vertices of B are never fixed. The selected set is independent in C, so these fixed placements are legal.

With $`\epsilon=\zeta\gamma^2`$ for an arbitrarily small fixed $`\zeta>0`$, the fixed-neighborhood counts are within $`\epsilon a,\epsilon b`$ of $`\gamma`$ times their full degrees, and the fixed order is $`\gamma n+O(\epsilon n)`$. In fact the conditional expectation loses at most $`\gamma\xi`$ times each cap by excluding B, and the ordinary dependency-color concentration on the bounded-degree conflict graph gives the remaining error with probability tending to one. Choose $`\xi`$ small enough relative to $`\zeta\gamma`$.

For a good cell whose contributors survive the deletion both are nonadjacent in C, so their joint fixing probability is at least $`\gamma^2`$ by the common-neighbor priority comparison. To count a pointwise repeat, the opposite endpoint remains free whenever its own independent thinning flag fails (or automatically if it lies in B). The localized bounded-difference proof in the [pointwise note](https://github.com/1337isnot1337/solved-conjectures/blob/65ec2a86fc6de677b9ab93600e18f09a3f9f9eac/research/bec-spectral-pointwise-reserves.md) gives simultaneous row and column reserves $`\Omega(\gamma^2 n)`$: its contributor sets, squared ranges and survival flag argument are unchanged under passing to an induced conflict graph, and $`D_0`$ is now constant. Low vertices have a linear raw-degree reserve. Comparison with the remaining order gives candidate minimum at least $`c_0\gamma^2 n`$ for an absolute $`c_0>0`$, for all residual bijections. Here $`c_0`$ can be taken independent of $`D_0`$ after the choices of $`\xi`$ and $`\zeta`$, since the initial good-cell fraction is absolute.

## Uniform cuts and the rotation

Let Z count the surviving good cells with both contributors fixed, without requiring either endpoint of the cell to remain free. Its conditional expectation dominates $`\gamma^2`$ times the good matrix after deleting B contributors. The second matrix concentration step of the spectral proof gives

~~~math
\|Z-\mathbb E[Z\mid\phi]\|=O(D_0\sqrt{nb}\log n)=o(n)
~~~

with conditional probability tending to one. It applies to the product resampling of priorities and flags; varying one status affects only its contributor rectangle, and each priority affects at most $`D_0+1`$ statuses. This event and the pointwise events hold for one fixing. No untested residual-mask dependence is included in Z.

Consider any cut S,T in the residual sides whose sizes are at least $`c_1\gamma^2n`$, for a fixed small constant $`c_1>0`$. If at least half of S are high, and c was chosen small enough that at least half of T are high, the deterministic expectation matrix of the original G has cut sum at least $`p_0|S||T|/4`$. The $`o(n)`$ norm deviation is negligible at these linear cut sizes. Choose $`\xi\le p_0 c_1^2\gamma^4/100`$ so the global deletion loss from B contributors is also negligible on every such cut. The conditional mean and second matrix bound show that the fixed repeated cells occupy a positive multiple of $`\gamma^2|S||T|`$. Both operator estimates apply to the realized S,T even if they depend on the fixing and a later residual bijection.

As in the spectral proof, an arbitrary full extension P of a residual bijection has raw multiplicity $`\mathbf1_S^{\mathsf T} A_HP A_F\mathbf1_T`$. Its constant part is at most $`|S||T|`$, and is at most $`3|S||T|/4`$ when at least half of S are low. Its norm error is at most $`acb\sqrt{|S||T|}`$, with normalized density at most $`c/(c_1\gamma^2)`$. Choose c sufficiently small relative to the already fixed $`\gamma,c_1,p_0`$ so this error is below a small fraction of the repeat credit. Subtracting repeated prohibitions then gives the candidate cut density $`\Omega(\gamma^2)`$; low-row cuts already have a constant reserve.

To order the constants, take the absolute hypergeometric lower bound and pointwise and cut coefficients first, choose $`\zeta`$ sufficiently small, choose the fixed $`D_0`$ large so its factorial tail is below a sufficiently small multiple of $`\gamma^4`$, and choose c last. Apply [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) with parameter a sufficiently small constant times $`\gamma^2`$ and $`c_1`$ small enough accordingly. The residual degree requirement follows since $`a\le\sqrt n=o(n)`$ and the parameter is fixed. This proves packing.

## Fixed-error equality example

Let $`a=b`$ be even and $`n=b^2+2b`$, with two target blocks of order n/2. Fix a sufficiently small positive absolute $`\eta`$. Use $`(b-t)`$-regular strongly spectral circulants inside both blocks and a t-regular bipartite circulant across them, with $`t`$ approximately $`(1/2-\eta)b`$ and rounded for parity. The construction is the same random-steps spectral construction used for [fixed-relative interfaces](https://github.com/1337isnot1337/solved-conjectures/blob/400e1b6b842d4ebb717b32fd58381105e41f6d5bf/research/bec-fixed-relative-degree-interfaces.md). On the constant and block-sign vectors the target adjacency has eigenvalues b and $`b-2t`$. The remaining norm is $`O(\sqrt{b\log n})`$ by combining the three centered block matrices. Thus the target is b-regular and its centered norm divided by b tends to $`2\eta>0`$; choose $`\eta<c/4`$. This meets the new condition but not the earlier vanishing norm condition, and the within-block edge excess is a fixed density bias rather than an error supported on a tiny patch. An a-regular source attains the exact product.

## Audit and attribution

The new part is the uniform high-conflict-degree count with a transposition carré du champ controlled by local affected rows, making a constant-rate fixing possible. The two repeat-matrix estimates and the rotation use the earlier method, with matrix concentration due to Huang–Tropp and the chain normalization and rotation due to Kim–Liu. Checked the target-test membership changes, the scalar high-moment bound, the deletion cost for both pointwise and cut counts, the order of constants, and the exact-degree example. No independent review, Lean, or priority claim.
