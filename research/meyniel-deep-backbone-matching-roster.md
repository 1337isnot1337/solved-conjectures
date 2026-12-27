# Matching cop-number bounds for deep bounded-depth tree backbones

Meyniel research, 27 December 2026 UTC. As in the [finiteness checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/dccdd27be454ee5c7bbcf1a952c4c820cbdae10e/research/meyniel-bounded-depth-backbone-finiteness.md), let \(M(r,h,p)\) be the worst ordinary cop number of \(G^p\) when \(G\) has an isometric \(r\)-dominating tree \(T\) with a spine \(P\) at tree distance at most \(h\) from all tree vertices. For integers \(r<h\) and \(R=r+h\le p<4r\),
\[
 M(r,h,p)=\Theta\!\left(1+\frac{4r-p}{p-R+1}\right)
\]
with absolute constants, uniformly even as \(h\) approaches \(3r\). More explicitly, for any \(h\ge0\) and \(R\le p<4r\) the upper bound is
\[
 1+\left\lceil\frac{4r-p}{2(p-R)+1}\right\rceil.
\]
When \(r<h\), \(R\le p<4r\), and \(2(p-R)+1\ge 4r-p\), the exact answer is two. If \(R>4r-1\), the finite regime begins at \(4r-1\) and the answer is two there, one thereafter. The shallow-backbone order \(h\le r\) was already given in the finiteness checkpoint. None of these statements settles ordinary Meyniel on general graphs.

## Two-sided distance estimate with a trailing band

Assign each vertex \(v\in G\) a tree anchor \(a(v)\) at distance at most \(r\); let \(\pi(v)\) be its tree projection to the path \(P\), indexed by the integers from \(0\) to \(D\). For a tree post \(u\), every vertex with anchor in \(B_{p-r}^T(u)\) can be captured in one turn. Also for any legal robber jump from \(x\) to \(y\), tree isometry and the two attachment costs give \(d_T(a(x),a(y))\le p+2r\).

Write \(w=p-r\), \(b=w-h=p-R\ge0\), \(g=2b+1\), and \(d=4r-p\ge1\). Take \(1+\lceil d/g\rceil\) posts at integer offsets in \([0,d]\) including both endpoints, with consecutive gaps at most \(g\). At sweep stage \(t\), the cop for offset \(j\) occupies coordinate \(\max(0,t-j)\). Thus there are front and back posts at \(t\) and \(\max(0,t-d)\), and every integer coordinate between them is within \(b\) of some post. Every robber position projecting to that interval can be caught immediately because its anchor is within \(h\) of its projection.

Start at \(t=0\). At each cop turn capture if possible. Otherwise maintain that the current robber \(x\) has projection strictly greater than \(t\), and advance all the posts to stage \(t+1\), moving by at most one edge per cop. The stage exists since \(x\) is to the right. For an uncapturable endpoint \(y\) after the advance, either \(\pi(y)>t+1\), as desired, or it must lie strictly left of the whole new band, so \(\pi(y)<t+1-d\). In this second case the band was not clipped at its left edge. The tree route from \(a(x)\) to \(a(y)\) passes through \(t\), since \(\pi(x)\ge t+1\) and \(\pi(y)\le t\); the tree route from \(a(y)\) to \(t\) passes through the new back post at \(t+1-d\). At old stage safety and new stage safety respectively give
\[
\begin{aligned}
 d_T(a(x),t)&\ge w+1,\\
 d_T(a(y),t)&=d_T(a(y),t+1-d)+(d-1)\ge w+d.
\end{aligned}
\]
Together they require a jump with tree-anchor distance at least \(2w+d+1=p+2r+1\), impossible. This is the invariant, and at the end of the finite path no safe right position exists. If the robber ends in a threatened position it is caught on the following cop turn. No capture on intermediate vertices and no confinement of the robber is assumed. In particular the band length is the deficit \(4r-p\), not the full projected jump budget \(p+2r\).

## Lower bounds and endpoints

For \(R\le p\le4r-2\) and \(h>r\), the [deep-backbone incidence construction](https://github.com/1337isnot1337/solved-conjectures/blob/b56b3caa989a5e31953b7c478a80cffb656109d1/research/meyniel-deep-backbone-finite-roster-lower.md) gives
\(\Omega(1+(4r-p-2)/(p-R+1))\). Since \(p-R+1\ge1\), replacing \(4r-p-2\) by \(4r-p\) changes this positive expression by at most an absolute factor three. At \(p=4r-1\) the claimed order is constant, so even the trivial lower bound suffices for the order.

To see that one cop is not enough in the stated exact-two range (indeed anywhere with \(h>r\), \(R\le p<4r\)), if \(p<3r\) use the [isometric path counterexamples to cop-win](https://github.com/1337isnot1337/solved-conjectures/blob/99572b69ba499d7d753cb12257e87aecb1ccbc6a/research/meyniel-path-backbone-exact-one-cop-threshold.md) for \(2r\le p\le3r-1\). Otherwise put \(h'=p-3r+1\) so \(1\le h'\le r<h\); the [sharp interpolation construction](https://github.com/1337isnot1337/solved-conjectures/blob/859258c78a3c782d0b71d3bf91d2271e93b684c4/research/meyniel-bounded-depth-backbone-sharp-threshold.md) needs at least two at this exact power, one below \(3r+h'\). For \(R>4r-1\) the already proved [unrestricted tree endpoint](https://github.com/1337isnot1337/solved-conjectures/blob/d5f2601289c57d45cec823e61fc68287b7981946/research/meyniel-tree-backbone-exact-two-cops.md) applies; its depth-\(r\) spoked alternative in the interpolation construction supplies the lower bound at \(4r-1\). One cop suffices for \(p\ge4r\) by the earlier tree sweep.

## Prior art and review status

This uses the tree-anchor estimate from the earlier handoff and the spine projection used in the path sweep, but holds only a short trailing band, and charges its length via a two-sided safe-endpoint distance estimate. Compare classical guarded paths in [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf) and the distinct capture conventions in [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987). [Erde v2](https://arxiv.org/html/2611.36721v2) gives the weak-exponent result, not the universal square-root bound. The bounded primary-source check does not establish novelty or priority. Self-audited directly in Dot; no independent mathematical review, formal verification, or hosted publication PR.
