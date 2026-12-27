# Sharp clustering of odd-defect critical shortcuts, and a limit of spine sweeps

Meyniel research, 27 December 2026 UTC. Suppose a path \(P\) \(r\)-dominates \(G\) and has additive defect at most \(\delta=2k+1\), for integers \(r\ge1,k\ge0\). Fix radius-\(r\) anchors as in the [critical shortcut criterion](https://github.com/1337isnot1337/solved-conjectures/blob/872742bb6ff1213749240d590e8283c6c9839e46/research/meyniel-odd-defect-critical-shortcut-residues.md), and consider power \(p=3r+k\). Write \(d=r+k+1\), \(L=2d\), and \(W=2r+k+1\). All critical shortcut intervals (anchor difference \(L\)) share a path interval of length at least \(k+1\); equivalently the span of their left coordinates is at most \(W\). The bound is sharp for every parameter pair. Indeed there is a graph with a critical interval starting at each integer from \(0\) to \(W\); no forward slab-sweep certificate of the previous note is possible for its prescribed nearest anchors, yet the graph power has a universal vertex. Thus the certificate cannot by itself resolve the odd-defect case. The graph that defeats the certificate is not a robber win and is not a Meyniel counterexample.

## Clustering inequality

In fact take any pair of path intervals \([a,b],[c,e]\), ordered by their starts \(a\le c\), and any available walks between their endpoints saving \(s_1,s_2>0\) over the path intervals. Suppose also \(b\le e\). Follow the first walk, travel on the path from \(b\) to \(c\), and follow the second walk. Its length is
\[
 e-a-s_1-s_2+2\max(0,b-c).
\]
The defect assumption bounds the savings of this combined walk, so \(s_1+s_2\le\delta+2\max(0,b-c)\). Both critical intervals have length \(L\), and each saves exactly \(\delta\): the associated edge and two attachments give a walk of length at most \(C=2r+1=L-\delta\), and defect forbids a shorter one. Thus any two critical intervals overlap in at least \(\lceil\delta/2\rceil=k+1\) edges. Taking the earliest and latest starts yields the common overlap and the claimed span \(L-(k+1)=W\). The same pair inequality also applies to noncritical intervals with varying savings, under the stated ordering of their terminal coordinates.

## Sharpness and an exact metric model

Use a path with integer coordinates \(0,\ldots,W+L\). For each \(a\in\{0,\ldots,W\}\) add a private corridor of length \(C=2r+1\) between \(a\) and \(a+L\), with no other edges. All internal corridor vertices are within \(r\) of the nearer endpoint; choose that endpoint as their anchor. The middle edge of each corridor is critical. On path vertices the graph metric is exactly that of the weighted path with chords of weight \(C\), because corridor interiors have degree two.

Between any two path vertices, a shortest weighted walk can use at most one chord. To prove this it suffices to remove two consecutive chord uses from consideration (consecutive among uses of chords, with a path segment in between). If a shortest simple path uses distinct chords, order their intervals as \([a,a+L]\) and \([c,c+L]\), with separation \(u=c-a\in[1,W]\). Reverse the path if necessary so the first chord used is the earlier interval. The intervening path segment can have length only at least the absolute coordinate difference of its endpoints. Of the four directions of chord use:
- Both forward: cost at least \(2C+L-u\), versus at most \(C+u\) by one chord and path travel. The latter is no larger because \(u\le W=L-\lceil\delta/2\rceil\), hence \(2u\le L+C\).
- First forward, second backward: cost at least \(2C+u\), versus path travel of length \(u\) between the extreme endpoints of this walk segment.
- First backward, second forward: cost at least \(2C+u\), again versus path travel of length \(u\).
- Both backward: cost at least \(2C+L+u\), versus path travel of length \(L-u\).

Select a shortest walk with the fewest chord uses. It has no repetition (all weights positive), and the replacements above strictly reduce its length or reduce its count of chords without increasing length. This proves the assertion. Replacing a single used chord by the original path interval costs \(\delta\). Therefore the path's additive defect is at most \(\delta\), and it equals \(\delta\) by applying the bound to any chord endpoint pair. No finite-order experiment is used to prove sharpness.

## The obstruction is to the certificate only

The previously proved forward step test accepts \(t\to t+b\) for \(1\le b\le d\) only if every anchor gap crossing the slab strictly is at most \(p+b-2r=d-1+b\). For each \(1\le t\le W+1\) the critical interval with start \(t-1\) strictly crosses every such slab: its far endpoint is \(t-1+2d>t+b\), since \(d\ge2\). Its gap exceeds \(d-1+b\). The initialization range is \([0,w]\) with \(w=p-r=W-1\), and the termination range begins at \((W+L)-w=L+1\). Thus an initial post other than \(0\) is blocked; any first step from \(0\) lands in the blockage since \(d\le W\). This proves failure of the certificate for the specified anchors, not failure of other possible strategies.

On the other hand the path vertex \(W\) is within \(W\) of every graph vertex. A path vertex left of it is within \(W\) by path travel. A path vertex \(W+j\), \(0\le j\le L\), can be reached by path travel of length \(j\) or by the last corridor followed by backward path travel of length \(C+L-j\); the smaller integer is at most \(\lfloor(C+L)/2\rfloor=W\). For a corridor vertex at offset \(z\) from \(a\), the two routes along the path to its corridor endpoints and then along the corridor have lengths \(W-a+z\) and \(a+L-W+C-z\). They sum to \(C+L\) because \(a\le W\le a+L\). Again one length is at most \(W\). Since \(W\le p\), the cop starting at \(W\) catches any robber on the first turn.

## Sources and review

The critical-edge definition and sweep test are from the immediately preceding research note. The bounded primary-source check revisited [Frankl's ordinary game](https://www.renyi.hu/~pfrankl/1987-2.pdf), [alternative metric pursuit games](https://arxiv.org/abs/1308.3987), and [Erde v2](https://arxiv.org/html/2611.36721v2), which does not settle the full square-root conjecture. No priority claim is made. Self-audited directly in Dot; no independent mathematical review, formal verification, or hosted publication PR.
