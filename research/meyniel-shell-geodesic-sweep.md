# Shell-geodesic obstructions to a one-cop sweep

Meyniel research checkpoint, 27 December 2026 UTC. A new sufficient condition for one cop in powers around an isometric \(r\)-dominating tree (including a path): one need only control **geodesics entirely in a specified outer shell**, not every robber move. At \(p=4r-1\), a failed one-step sweep requires an exact length-\(p\) geodesic on the outermost layer, a doubled geodesic between its anchors, and a largest-possible anchor jump on an edge of that geodesic. These are necessary for failure of the sweep, hence necessary for failure of one-cop play, but not sufficient for evasion.

## Shell criterion

Fix a nearest tree anchor \(a(v)\) for every vertex and write \(h(v)=d_G(v,T)\le r\). Let \(p\ge2r\), \(w=p-r\). For an integer \(0\le h\le r\) let \(\Lambda_h\) be the maximum length of a \(G\)-geodesic all of whose vertices have radial distance \(>h\), with value 0 if the layer is empty. Then \(G^p\) is cop-win whenever
\[
 p\ \ge\ \max\left(2r+2h,\ 2r+\left\lceil\frac{\Lambda_h}{2}\right\rceil\right).
\]
More generally, it suffices that every pair at distance in \([2p-4r+1,p]\) have at least one geodesic meeting the radius-\(\lfloor (p-2r)/2\rfloor\) tube around \(T\).

**Proof.** Root \(T\) and start the cop at the root. At \(t\), capture if possible; else the robber's current anchor \(A\) in the surviving rooted subtree is at distance at least \(w+1\). Move to the child \(u\) toward \(A\). Consider any alleged escaping jump \(x\to y\) with \(x\) safe from \(t\), \(y\) safe from \(u\), and \(B=a(y)\) on the \(t\)-side of the edge \(tu\). Then \(d_T(t,B)\ge w\) and \(d_T(u,A)\ge w\). Their anchor distance is at least \(2w+1\). If \(\ell=d_G(x,y)\), isometry gives
\[
 2p-4r+1\le\ell\le p.
\]
For any vertex \(z\) on any shortest \(y\)-to-\(x\) route, let \(j=d_G(y,z)\), \(c=a(z)\), and \(\eta=h(z)\). If \(c\) is on the \(u\)-side then the tree path \(B\to c\) crosses \(t\). Consequently
\[
\begin{aligned}
 d_G(t,x)&\le d_T(t,c)+\eta+\ell-j\\
 &\le h(y)+j+\eta-d_T(t,B)+\eta+\ell-j\\
 &\le 2r+2\eta.
\end{aligned}
\]
Here \(d_T(B,c)=d_G(B,c)\le h(y)+j+\eta\). If \(c\) is on the \(t\)-side instead, use the tree path \(A\to c\) through \(u\) and the other segment of the same shortest route; it gives \(d_G(u,y)\le2r+2\eta\). Thus every vertex on **every** shortest route for an escaping jump must have \(\eta>(p-2r)/2\). Under the shell criterion all such routes would lie above \(h\) and have length \(>\Lambda_h\), impossible. The same argument proves the geodesic-meeting condition directly. The robber is either caught next turn or its anchor is strictly inside the new rooted subtree; the sweep terminates.

Here is a useful variant of the sufficient condition: on the outer shell only, suppose the chosen anchor map satisfies \(d_T(a(x),a(y))\le d_G(x,y)+\delta\) whenever \(x,y\) admit a shortest route entirely in that shell and their distance is at most \(p\). Then for \(p\ge2r+\delta\) a jump within that shell cannot be an escaping jump, as \(p+\delta\le2w\). The map need not satisfy this inequality on any other pair.

## Exact one-step obstruction at \(p=4r-1\)

For a putative escape as above, \(2w+1=p+2r\). Thus all inequalities in the first anchor-distance comparison are equalities:
\[
 d_T(t,A)=w+1,\qquad d_T(u,B)=w+1,\qquad
 h(x)=h(y)=r,\qquad \ell=p.
\]
The spokes from \(B\) to \(y\) and from \(x\) to \(A\), concatenated with a shortest route from \(y\) to \(x\), form a geodesic of length \(6r-1\) from \(B\) to \(A\), different from the tree route. The shell argument forces every vertex \(z_j\) of the shortcut to have radial distance \(r\). In the estimate for a \(u\)-side anchor, safety requires \(d_G(t,x)\ge p+1=4r\), so equality forces
\(d_T(t,a(z_j))=2r+j-w\).
On the \(t\)-side it similarly forces
\(d_T(u,a(z_j))=2r+p-j-w\).
The anchors begin on the \(t\)-side and end on the \(u\)-side, so for some consecutive \(z_j,z_{j+1}\) the anchors change from the former side to the latter. Their tree distance is then
\[
 (2r+p-j-w)+(2r+(j+1)-w-1)=2r+1.
\]
This is the largest possible span for an edge of the outermost layer. In particular, **if a nearest-anchor choice puts the endpoints of every outer-layer edge at tree distance at most \(2r\), then \(G^{4r-1}\) is cop-win.** The criterion is not necessary: a cycle of length \(4r+2\) can be built from a path of length \(2r+1\) and a parallel route of two length-\(r\) spokes joined by one edge. That edge has unique nearest anchors at distance \(2r+1\), but the power at \(p=4r-1\) is complete.

For a path rather than a branching tree, orient it from \(B\) to \(A\) and number \(B\) as zero. The equality gives the sharper description: **every** nearest anchor of \(z_j\) has coordinate either \(j\) on the old side or \(j+2r\) on the new side. Indeed safety at \(t,u\) is independent of the anchor choice and the equalities apply to any such choice. No nearest anchor can be at either \(t\) or \(u\): on a path the estimates \(d_G(t,x)\le2r+2\eta\) and \(d_G(u,y)\le2r+2\eta\) apply whenever the coordinate is respectively \(\ge t\) or \(\le u\); overlap at \(t,u\) would require two different extreme coordinates. Thus the two equal geodesics make a simple cycle of length \(12r-2\), with no internal tree vertices on the shortcut (the route's spokes can meet the tree only at their anchors). For path backbones this cycle is nonisometric whenever \(12r-2>6r+2\), which holds for all \(r\ge1\), by the [sharp bound on isometric cycles near a path](https://github.com/1337isnot1337/solved-conjectures/blob/198278ff47b91dccfc245ea9ffc8ba363b33382a/research/meyniel-isometric-cycle-near-geodesic.md). It therefore cannot be analyzed solely as an isometric-cycle robber board.

## Attribution and status

Compare [González Hermosillo de la Maza–Mohar](https://doi.org/10.1016/j.ejc.2023.103809) on isometric guarding and [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) on metric capture and hyperbolicity. The shell argument uses ordinary endpoint capture and the path traveled by a hypothetical shortest route only as a metric witness. The recently [exact tree-backbone profile](https://github.com/1337isnot1337/solved-conjectures/blob/d5f2601289c57d45cec823e61fc68287b7981946/research/meyniel-tree-backbone-exact-two-cops.md) shows the extra criterion cannot hold automatically for branching backbones. The universal path-backbone question at \(4r-1\) is not decided here. [Erde v2](https://arxiv.org/html/2611.36721v2) does not settle original Meyniel. Self-audited directly in Dot, with no independent review, formal verification, or hosted publication PR; no priority claim.