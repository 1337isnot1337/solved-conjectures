# Arbitrary disjoint detours in a four-cycle-free mixing core

15 December 2026. [Chvátal's toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390), extending [spectral pairing extension](SPECTRAL-PAIRING-EXTENSION.md). Scoped result, not unrestricted toughness. Written self-audit; no independent review, Lean verification or priority claim.

## Statement

Take the simple orthogonal polarity graph of a projective plane of order $q$, with one vertex removed, for sufficiently large prime powers $q$. Delete at most $q/4096$ more incident edges at each remaining vertex to obtain a core $H$. For **any** collection of internally vertex-disjoint exterior paths with distinct core terminals and no other core vertices, the enlarged graph has a cycle through all core vertices using each prescribed path consecutively. If the paths cover the exterior it is Hamiltonian. The result includes no supplied paths, arbitrary mixtures of paired and unpaired core vertices, and full occupancy. Traversal directions are not specified.

Use $N=q^2+q$, $d=(q+1)N/(q^2+q+1)$, $\lambda=\sqrt q$, and $\rho=1/128$. Eventually $H$ has minimum degree at least $(1-\rho/16)d$, maximum degree at most $q+1$, and $\lambda^2 N/d^3\le3/2$. The full polarity matrix including loops gives the upper mixing bound
```math
 e_H(A,B)\le \frac dN|A||B|+\lambda\sqrt{|A||B|}
```
even for overlapping sets, with the count interpreted as ordered pairs. This follows from the same indicator decomposition as in the pairing note, without requiring disjointness; discarding loops and edges only lowers these counts.

## Orient first, then dispose of the exceptions

Let $P$ be the core terminals paired by the paths and $U$ the other vertices. A bundle is either one prescribed terminal pair or a singleton of $U$. A pair has an entry and an exit, independently uniformly oriented; a singleton serves as its own entry and exit. There are $K=N-|P|/2$ bundles, each with distinct entry among all entries and distinct exit among all exits. The directed graph on bundles has arc $i\to j$ for distinct $i,j$ when the physical exit of $i$ is adjacent in $H$ to the entry of $j$.

For each role, conditional on its own bundle orientation, the degree has expectation at least one half of the physical degree plus one half of the number of physical neighbours in $U$, minus one for the possible partner. Within each other pair, two neighbours yield one guaranteed contribution and one neighbour yields a fair independent choice. The singletons contribute deterministically. The number of nonconstant indicators is at most $q+1$. Hoeffding at deviation $d^{2/3}$, followed by a union bound on the $2K$ degrees, yields one orientation simultaneously attaining these lower bounds up to an additive $o(d)$. This holds uniformly for every collection of detours. Fix the orientation.

**At least $\rho N$ terminals.** Here $K\le(1-\rho/2)N$. Every semidegree is at least $(1/2-\rho/16)d$ eventually. Put $K'=K$ and do not contract further.

**Fewer than $\rho N$ terminals.** Call a physical vertex bad if it has fewer than $d/4$ neighbours in $U$. A bad vertex has more than $0.74d$ neighbours in $P$ by the minimum degree bound. For their set $B$, upper mixing between $B$ and $P$, allowing overlap, implies for nonempty $B$ that $(0.74-\rho)d |B|\le\lambda\sqrt{|B||P|}$. Since $0.74-\rho>1/\sqrt2$, this gives $|B|\le2\lambda^2 |P|/d^2\le3\rho d$. Call a bundle bad if it contains any bad vertex, so the number $b$ of bad bundles is at most $|B|$.

Greedily place each bad bundle in a disjoint directed three-bundle path with a good predecessor and a good successor. Each bad bundle has indegree and outdegree at least $(1/2-\rho/16)d$. When selecting the two neighbours, exclude all bad bundles, the at most $2b$ previously used good bundles, and then the newly chosen predecessor. This excludes at most $3b+1\le9\rho d+1$, strictly below each degree bound for large $q$. Thus the paths exist and their two links are actual $H$ edges. Contract each entire path into one new bundle with the predecessor entry and successor exit. There are $K'=K-2b$ bundles. Every retained endpoint is a good physical vertex. Before the contraction its role had degree at least $0.62d$ eventually, using the extra $d/4$ neighbours in $U$. In its new role at most $2b$ former entries or exits disappeared, and at most one additional candidate belongs to the same new bundle. The new semidegree is at least $0.62d-2b-1>0.56d$ eventually. Crucially, there is no need to assume the exceptional bundles avoid the prescribed detours; their entire paths were contracted.

## Finish by thinning

In either case, $K'$ lies between $N/2-o(N)$ and $N$. Entries of different current bundles remain distinct, as do exits; overlaps between the sets of entries and exits are now harmless because the upper mixing bound permits overlap. Set $\ell=\log K'$, $p=\ell^{10}/K'$, $\theta=pN/d$, and $\alpha=\rho/32$. Independently retain each post-contraction arc with probability $\theta$. Its degree expectation is at least $\theta(1/2-\rho/16)d$ in the first case, and at least $0.56\theta d$ in the second. In the first case,
```math
 (1/2+2\alpha)K' d/N
 \le (1/2+\rho/16)(1-\rho/2)d
 \le (1/2-3\rho/16)d,
```
so the expectation exceeds the target $(1/2+2\alpha)K'p$ by a fixed positive fraction of $K'p$ in both cases. Lower-tail concentration and a union bound give the semidegree test. The small and large set upper-count tests use exactly the sums bounded in [spectral pairing extension](SPECTRAL-PAIRING-EXTENSION.md), now with $K'$ replacing the number of pairs: $\theta\lambda=o(1)$, the small set expectation is at most $(\ell^2+o(1))|S|$, and the large set upper relative error is at most $\theta\lambda/\ell^{1.1}=o(1)$. Thus all hypotheses of [Ferber–Nenadov–Noever–Peter–Škorić, Theorem 3.2](https://arxiv.org/pdf/1410.2198) hold after a suitable thinning.

Lift their directed Hamilton cycle by expanding each contracted path, traversing each of its ordered bundles in turn. Then expand each prescribed exterior path in the corresponding orientation. The original bundles partition the core, contracted paths are disjoint, and prescribed interiors are disjoint and external. Every edge between bundles and inside the contracted three-bundle paths is an actual core edge. No core vertex repeats, and every prescribed detour remains consecutive.

## Attribution and limits

The directed absorption theorem and the polarity matrix are prior work, not new claims. See [the original directed theorem](https://doi.org/10.1016/j.jctb.2017.03.006), [Tait–Timmons on polarity graphs](https://mathweb.ucsd.edu/~mtait/IndependentSets.pdf), and [Glock–Munhá Correia–Sudakov on spectral Hamiltonicity](https://doi.org/10.1016/j.aim.2024.109984), which does not itself impose these arbitrary detours. The quantified exceptional-bundle reduction is recorded without an originality priority claim. The result is restricted to this mixing family and its stated local deletions; it does not imply that arbitrary sufficiently tough graphs have such a core or that they are Hamiltonian. The degree loss constant is not claimed sharp.

## Other mixing families, directed detours, and prescribed endpoints

The proof also works without polarity graphs. Assume the same upper-mixing inequality for every pair of sets with ordered-edge counts, and scales $d/\log^{10}N\to\infty$, $\lambda\log^{10}N/d\to0$, and $\lambda^2 N/d^3\le C$ for some fixed $C>0$. Set $\rho=1/(128\max(1,C))$ and assume minimum degree at least $(1-\rho/32)d$. Then every given family of disjoint exterior detours extends to the same spanning cycle. Up to $\lfloor\rho d/64\rfloor$ of the detours can have prescribed orientations. To obtain a spanning path from any unused core vertex $s$ to any other unused core vertex $t$, include a virtual pair directed from $t$ to $s$ and cut that step afterwards; the pair uses one place in the orientation budget. The other detours and required directions are preserved.

To prove this, fix the prescribed orientations and choose the rest independently. The mean for each role loses at most one for its own excluded pair, plus at most one per fixed choice, compared to one half of its endpoint degree plus one half of its singleton-neighbour degree. Thus the mean has a uniform lower bound $(1/2-\rho/32)d-1$, improved by $d/8$ on endpoints with at least $d/4$ singleton neighbours. For each baseline $\mu_0$ just given, the probability of falling below $\mu_0-d^{2/3}$ is at most $\exp(-c d^{1/3})$ for an absolute $c>0$ and large $N$: the Chernoff lower-tail exponent $(\mu-L)^2/(2\mu)$ for the threshold $L=\mu_0-d^{2/3}$ increases in the actual mean $\mu$ for $\mu\ge\mu_0$. This avoids any maximum degree assumption. After the union bound, the preliminary semidegree is at least $(1/2-\rho/16)d$, and good endpoint degrees are at least $0.62d$, just as above.

The large-terminal case is unchanged. In the other case there are at most $2\lambda^2|P|/d^2\le 2C\rho d$ bad bundles by the previous all-set mixing calculation. Greedy routing excludes at most $6C\rho d+1$ candidates, and contracting all the three-bundle paths loses at most $4C\rho d+1$ from each retained endpoint degree. By the definition of $\rho$ these are at most $6d/128+1$ and $4d/128+1$, so the earlier strict inequalities for choosing neighbours and achieving the post-contraction $0.56d$ bound still hold. The thinning step and directed theorem use only the stated scale hypotheses. No prescribed direction is changed in any contraction or lift. The ordered path corollary deletes just the virtual step from $t$ to $s$; for multiple requested terminal pairs, the cyclic order of several virtual steps would also need control and is not claimed.

For example, a nearly full-degree subgraph of a regular graph with second absolute adjacency eigenvalue $O(\sqrt d)$ and degree $d=\Omega(\sqrt N)$ satisfies the all-set mixing and scale conditions. This supplies examples, not an implication from toughness alone.

Run `node research/chvatal-toughness/check_spectral_mixed_detours.js` for a bounded replay of the bundle bookkeeping on 27 explicit polarity-core inputs. It checks coverage of the original bundles, physical predecessor and successor arcs, distinct retained endpoints, and the exact post-contraction degree loss bound. It does not attempt to verify the asymptotic probability estimates or run the cited absorbing argument.
