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

## Matching padding removes the quadratic growth requirement

This second extension does not require $\lambda^2N/d^3$ to be bounded. Retain the upper-mixing inequality for all pairs of sets with ordered-edge counts, $d/\log^{10}N\to\infty$, and $\lambda\log^{10}N/d\to0$. Fix $0<\varepsilon<1/6$. It is enough to assume minimum degree at least $fd$, where $f=2/3+\varepsilon$. Every family of disjoint exterior detours extends to a spanning cycle of the core and prescribed paths, with up to $\lfloor\varepsilon d/16\rfloor$ detours given a direction. The same one-virtual-pair argument gives a spanning path from any unused $s$ to any other unused $t$, with the virtual pair counting toward the direction budget. No even-order assumption is needed. This applies to appropriate sparse spectral expanders after any fixed local deletion margin below one third, not a condition derived from toughness.

**Proof.** Reserve the prescribed detours first and take an inclusion-maximal matching in the subgraph induced by the remaining core vertices. Add its edges as physical two-vertex bundles. This creates no overlaps with any detour. The only remaining singleton vertices form an independent set $I$ in $H$; this is maximality inside the unused set, not any assertion that the original whole graph has a perfect matching. For $x=|I|/N>0$, count edges from $I$ to its complement:
```math
 fd|I|
 \le d(1-x)|I|+\lambda\sqrt{|I|(N-|I|)}.
```
Consequently $x\le1-f+(\lambda/d)\sqrt{(1-x)/x}$. For large $N$ this gives $x\le1-f+\varepsilon/4$: if the bound failed then $x$ would be at least the positive constant $1-f+\varepsilon/4$, while the error would tend to zero. The assertion is automatic when $I$ is empty. All nonsingleton bundles now have exactly two core vertices, even when the exterior detour itself is long. The number of bundles is $K=(N+|I|)/2\le(2-f+\varepsilon/4)N/2$.

Orient the bundles as before, fixing the required directions. Conditional on its own orientation, any role has mean degree at least $fd/2-1-\varepsilon d/16$, ignoring the extra nonnegative singleton-neighbour contribution. Lower-tail Chernoff at deviation $d^{2/3}$, using this baseline even if the actual mean is greater, gives an orientation with minimum semidegree at least $(f/2-\varepsilon/8)d$ eventually, uniformly over all choices of original detours and the added matching. Each pair still has exactly one entry and one exit, every singleton is counted once in each role, and the matching edges are held inside their bundles.

Set $p=\log^{10}K/K$, retain each directed arc independently with probability $pN/d$, and take $\alpha=\varepsilon/16$ in Definition 3.1 of [Ferber–Nenadov–Noever–Peter–Škorić](https://arxiv.org/pdf/1410.2198). Before thinning, the target semidegree divided by the retention probability is at most
```math
 (1/2+2\alpha)\frac{Kd}{N}
 \le \left(\frac{2-f+\varepsilon/4}{4}+\frac{\varepsilon}{8}\right)d.
```
Here $K/N\le1$, and the proved lower bound exceeds the right hand side by at least $7\varepsilon d/16$, since $(3f-2)/4=3\varepsilon/4$. Thus the thinned degrees pass by lower-tail concentration. Since entries and exits remain injective and all-set upper mixing holds, the small-set and large-set upper-tail calculations from [spectral pairing extension](SPECTRAL-PAIRING-EXTENSION.md) apply exactly as before, with $K$ in place of the number of pairs. The cited directed Hamilton cycle lifts through both the prescribed paths and the artificially added physical matching edges. Those edges are in $H$, so the lift uses no extra virtual edges other than the optional endpoint pair, deleted to obtain the requested path. All fixed directions are preserved.

**Scope and source audit.** The near-regular exceptional-bundle proof remains useful as a different local repair mechanism; this argument instead changes the number of bundles before applying directed absorption. The directed theorem is prior work. [Spectral Hamilton resilience and approximate decompositions](https://arxiv.org/abs/2507.22807) also extend specific sparse matching systems, but the present scope allows a user-supplied spanning family of paths with virtual endpoints, not just an internal matching divided into small pieces. [Rainbow resilience](https://arxiv.org/abs/2609.26655) imposes avoidance constraints, not a prescribed detour traversal. This bounded source check is not a priority certification. The minimum-degree threshold is sufficient for the above argument, not claimed sharp. No independent review or Lean verification.

## Matching obstruction: one-third local resilience is asymptotically sharp

The constant $2/3$ in the degree hypothesis of the matching-padding theorem is asymptotically necessary even when no traversal directions are prescribed. For every fixed $f<2/3$, choose a fixed $a$ with $1/3<a<1-f$. On $N$ core vertices take a set $I$ of size $(a+o(1))N$, with even complement $P$, remove every edge inside $I$ from a complete core, and pair $P$ arbitrarily by prescribed exterior paths of length two with distinct middle vertices. With $d=N$ and $\lambda=1$, the simple core has the required upper mixing (already true with error zero for this density scale) and has minimum degree at least $fd$ for large $N$. But each vertex of $I$ needs two core incidences into $P$ in any cycle that spans the core and includes the prescribed paths. Each vertex of $P$ has only one available core incidence, because its other incidence is occupied by its prescribed path. This forces $2|I|\le |P|$, contrary to $|I|>N/3$. It is an obstruction to the mixed-detour extension problem, not to Hamiltonicity of the core alone and not a counterexample to Chvátal.

The threshold is sharp also within the **sparse four-cycle-free model from this paper**. In the polarity core after one vertex is removed, choose $I$ uniformly among all subsets of an integer size with even complement and size $(a+o(1))N$. For each vertex, its number of retained-core neighbours in $I$ is hypergeometric with mean $(a+o(1))d$. For example, its probability of deviating upward by more than $d^{2/3}$ is at most $\exp(-c d^{1/3})$ for some absolute $c>0$ by the standard without-replacement concentration bound; here degrees of the original core are within a constant of $d$. Since $d$ grows on the order of $\sqrt N$, the union bound gives a choice of $I$ with all these neighbour counts at most $(a+o(1))d$. Delete just the edges with both endpoints in $I$. The new minimum degree is at least $(1-a-o(1))d>fd$, and at each vertex the deletion cost is at most $(a+o(1))d$. Upper mixing is still one-sided valid, and four-cycle-freeness is preserved. The exact same incidence obstruction applies to the virtual pairs on all of $P$, represented if desired by distinct prescribed exterior two-edge paths.

Hence in these polarity graphs, for every fixed positive margin, fewer than $(1/3-\text{margin})d$ local deletions still allow every mixed-detour family by the preceding theorem, whereas $(1/3+\text{margin})d$ deletions can destroy that universal extension property. This is an asymptotic threshold for that property and family, not an assertion at equality or a novelty claim. Dense join counterexamples use a standard independent-set capacity argument; the sparse example transfers that argument without creating thick joins. Written proof, no independent review.

## Toughness-sensitive degree threshold

The matching-padding argument keeps separate information from the minimum degree and the independent set size. Under the same upper-mixing and scale assumptions, fix constants $0\le a<1$ and $0<\eta<1/8$. Suppose the independence number is at most $aN+o(N)$ and the minimum degree is at least $((1+a)/2+\eta)d$. Then every prescribed mixed-detour family extends, again with up to $\lfloor\eta d/16\rfloor$ required orientations and the one-virtual-pair endpoint corollary.

Indeed the padding leaves an independent set of singletons, so $K/N\le(1+a+o(1))/2$. The pre-thinning semidegree obtained by the orientation argument is at least $((1+a)/4+3\eta/8)d$ eventually: take half the minimum degree, subtract at most $1+\eta d/16$ for the own bundle and fixed directions, and use the same $o(d)$ Chernoff error. With directed-theorem parameter $\alpha=\eta/16$, the required pre-thinning semidegree is $(1/2+2\alpha)K d/N$; this is at most $((1+a)/4+\eta/8+o(1))d$. Thus the proof has a fixed positive margin, and all upper-set counts and the lift are unchanged.

In particular, if the actual core is $t$-tough for a fixed $t>0$, take $a=1/(t+1)$. Whenever an independent set contains at least two vertices, deleting its complement produces exactly as many isolated components as vertices of that independent set, so $|I|\le N/(t+1)$. A singleton creates no issue for the asymptotic bound. Consequently a $t$-tough core in the stated mixing class already suffices at relative minimum degree
```math
 \frac{t+2}{2(t+1)}+\eta .
```
Equivalently, for any fixed $\gamma>0$, relative minimum degree $1/2+\gamma$ suffices after imposing an appropriate constant toughness, for instance any fixed $t\ge1/\gamma$ with $\eta=\min(\gamma/2,1/16)$. This meets near-half relative resilience after a separate toughness hypothesis; it is **not** a proof from toughness alone because the upper-mixing, growth, and degree hypotheses are still needed. No sharpness is claimed for the toughness-sensitive threshold.

Relevant distinctions remain as in the preceding sections. In particular, [Glock–Kühn–Osthus, Lemma 7.2](https://pure-oai.bham.ac.uk/ws/files/30373137/cycledec4.pdf) gives spanning linkage for small matchings in dense lower-regular graphs; the above conclusion instead keeps an arbitrary number of disjoint supplied detours in one cycle, allowing virtual pairs and sparse upper-mixing cores. The independent-set bound for toughness is standard. Written self-audit; no priority or independent review claim.

## Occupancy-sensitive improvement from odd components

Retain the all-set upper mixing and growth assumptions. Fix toughness $t\ge1$ and a lower relative minimum-degree bound $0<f\le1$. Write $P$ for the prescribed terminals, $p=|P|/N$, $W=V(H)\setminus P$, and $\Delta=|W|-2\nu(H[W])$ for the number missed by a maximum matching of the unused vertices. Uniformly over terminal sets,
```math
 \frac{\Delta}{N}\le
 \max\!\left(0,\frac{p}{t}-\left(1-\frac1t\right)\max(0,f-p)\right)+o(1).
```
In combining bounds, one can also use $\Delta/N\le 1-p$ and $\Delta/N\le 1/(t+1)+o(1)$ from the unmatched independent set. Let $D$ be the minimum of these three bounds without the $o(1)$ terms. For any fixed $0<\eta<1/8$, if $f\ge(1+D)/2+\eta$, the same mixed-detour extension holds, including at most $\lfloor\eta d/16\rfloor$ prescribed directions and the one-virtual-pair corollary (count both of its endpoints in $P$). In particular, if $p\le (1-1/t)f$, then it suffices that $f\ge1/2+\eta$. For example, a 2-tough mixing core at $f=0.55$ can route arbitrary detours occupying at most 27.5% of the core vertices, below the uniform-in-occupancy sufficient degree of $2d/3$ for $t=2$.

**Proof and audit.** The Tutte–Berge formula (Berge, *Sur le couplage maximum d'un graphe*, C. R. Acad. Sci. Paris 247 (1958), 258–259) provides $X\subseteq W$ with $\Delta=o(H[W\setminus X])-|X|$, where $o(G)$ counts odd components. Put $x=|X|/N$. Consider any subsequence with $\Delta/N$ bounded away from zero. There are at least $\Delta$ odd components, so at least two eventually. Toughness on the actual deleted set $P\cup X$ gives $\Delta/N\le p/t-(1-1/t)x$. To bound $x$ from below, put $L=\lfloor\sqrt d\rfloor$ and take $A$ to be the union of odd components of order at most $L$. At most $N/(L+1)=o(N)$ odd components are omitted, so $|A|\ge\Delta-o(N)$ and hence is linear on this subsequence. Each vertex of $A$ has at most $L-1=o(d)$ neighbours in its own surviving component, and none in any other surviving component. Thus its remaining neighbours lie in $P\cup X$. Averaging upper mixing from $A$ to $P\cup X$ gives
```math
 f\le p+x + \frac{L-1}{d}+\frac{\lambda}{d}\sqrt{\frac{|P\cup X|}{|A|}}
      =p+x+o(1).
```
Combine with $x\ge0$. Since $1-1/t\ge0$, substituting the lower bound for $x$ gives the claimed upper bound. Uniformity follows by contradiction: any fixed positive violation would give exactly such a subsequence with linear deficiency, as the right-hand side without the error is nonnegative. This also handles empty or connected leftovers, and makes no assertion of a perfect matching at equality.

Use a maximum, not just maximal, matching for the padding, so $K=(N+\Delta)/2$. The upper-bound calculations after thinning depend only on $K$ and injective entries and exits, not on which matching is used. The orientation and semidegree argument of the preceding section, with $D$ in place of $a$, leaves the same fixed margin. The matching is internal to $W$ and thus never consumes an endpoint of a prescribed detour. For the endpoint corollary, use the virtual pair before choosing the matching, as above.

Tutte–Berge, the directed absorption theorem, and the basic independent-set bound are prior results. For comparison, [toughness and k-factors](https://doi.org/10.1002/jgt.3190090106) concerns spanning factors without prescribed exterior paths, and [pseudorandom Hamilton resilience](https://arxiv.org/abs/2507.22807) does not establish the occupancy-dependent estimate here. This is a sufficient criterion in the stated spectral model. It does not show that arbitrary tough graphs admit such cores, and there is no priority or independent review claim.

## Sharp asymptotic matching deficiency in the full upper-mixing class

Put $z=\max(0,f-p)$ and $s=p+z=\max(p,f)$. The exact worst-case asymptotic matching deficiency at fixed fractions $f,p$ and fixed $t\ge1$ in this class is
```math
 Q=\max\!\left(0,\min(s/t,1-s)-z\right).
```
Specifically, uniformly over input terminal sets, $\Delta/N\le Q+o(1)$, and there are dense examples achieving $Q+o(1)$ at each fixed limiting occupancy $p$. This is sharpness of matching padding, not of Hamiltonian detour extension. The semidegree corollary above can use $Q$ in place of $D$.

**Upper bound.** In the previous proof, on any subsequence with positive linear deficiency, the same witness has $x\ge z-o(1)$. The number of odd components is bounded both by toughness and by the number of surviving vertices, so
```math
 \Delta/N\le\min((p+x)/t,1-p-x)-x.
```
The right side is the minimum of two nonincreasing functions of $x$, since $t\ge1$. Substituting $z$ loses only $o(1)$. Any fixed positive violation supplies the requisite subsequence because $Q\ge0$.

**Construction.** Take an even terminal count within two of $pN$, rounded down. Build a universal clique $S$ of size $\lceil sN\rceil$, an independent set $I$ of size $\min(N-|S|,\max(0,\lfloor |S|/t\rfloor-1))$, and a clique $B$ on the remaining vertices. No edge joins $I$ to $B$. Choose all terminals in $S$. If any member of $S$ survives a deletion, the residual graph is connected, and otherwise it has at most $|I|+1$ components. When $I$ is nonempty, $|S|\ge t(|I|+1)$ by construction; when $I$ is empty the whole graph is complete. Thus the graph is $t$-tough. Every vertex has degree at least $\min(N-1,|S|)\ge f(N-1)$. With $d=N-1$ and $\lambda=1$, the all-set bound follows from $e(A,C)\le |A||C|$ and $|A||C|/N\le\sqrt{|A||C|}$. These parameters have the required growth. After removing the terminals, $I$ can only be matched to $S\setminus P$, leaving at least $\max(0,|I|-|S\setminus P|)$ unmatched. Dividing by $N$ gives $Q+o(1)$; the upper bound gives equality in the limit. Actual exterior two-edge paths, if desired, can realize any pairing of these even-many terminals.

This uses a standard split-graph construction and classical odd-component counts; compare [Minimal toughness in special graph classes](https://dmtcs.episciences.org/en/articles/12553) and [Bauer et al. on Tutte sets](https://doi.org/10.1016/j.dam.2007.02.002). The dense construction does not certify sharpness in a fixed sparse graph family. Written self-audit; no independent review or priority claim.
