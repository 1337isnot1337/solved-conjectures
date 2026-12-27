# Exact finiteness threshold for powers near an isometric dominating tree

Meyniel research checkpoint, 27 December 2026 UTC. Let \(r\ge1\) and let \(G\) range over finite connected graphs with an isometric \(r\)-dominating tree. In ordinary endpoint pursuit on \(G^p\):

- For every \(1\le p\le4r-2\), \(c(G^p)\) is unbounded over the class.
- At \(p=4r-1\), two cops always suffice.
- For \(p\ge4r\), the earlier one-cop sweep applies.

Thus **the uniform-finiteness threshold is exactly \(4r-1\)**. Whether one cop always suffices at that threshold is not claimed. This class theorem does not resolve Meyniel's conjecture. For \(p<2r\), the earlier [branching construction](https://github.com/1337isnot1337/solved-conjectures/blob/f79c992588e652ae5d28f84e761a3b6c92ab41e8/research/meyniel-powers-branching-backbone-rosters.md) already gives unboundedness; the new work fills \(2r\le p\le4r-2\) and proves the two-cop endpoint.

## Lower construction for \(2r\le p\le4r-2\)

Let \(w=p-r\), \(s=p-2r\), and take the standard biaffine graph \(H\) of order \(q\), a freely chosen prime power. Points \((x,y)\) and lines \((a,c)\) are adjacent for \(y=ax+c\); label points by \(x\) and lines by \(a\). This is a connected \(q\)-regular bipartite graph with no 4-cycle, and each open neighborhood has precisely one vertex per label. Use its uniform length-\(p\) subdivision \(S\) as a core. Original vertices belong to \(H\).

Build a tree \(T\) with a common root and one length-\((w+1)\) main arm per label. Every original vertex has anchor at its label tip. For a corridor vertex \(v\), choose its nearer original endpoint \(e(v)\), breaking an exact tie arbitrarily, and let \(i=d_S(v,e(v))\le\lfloor p/2\rfloor\). If \(i<r\), anchor \(v\) directly on its assigned arm at depth \(w+1-i\). If \(i\ge r\), give **this particular corridor vertex** a private twig that branches off its assigned arm at depth \(p-2i\), of length \(i-r+1\), and use the twig tip as anchor. At depth zero the twig attaches directly at the root. All anchors still have depth \(w+1-i\). Add a private length-\(r\) spoke from every core vertex to its anchor. The resulting \(G\) is \(r\)-dominated by \(T\). In contrast to the earlier construction, the special twig's attachment climbs the assigned arm as the index moves away from the middle, and its rooted depth is tracked exactly.

**Isometry audit.** It suffices to prove
\[
 d_T(F(u),F(v))\le d_S(u,v)+2r,
\]
because each excursion between tree vertices through the core pays two length-\(r\) spokes. Let \(i,j\) be the assigned core distances of \(u,v\).
- If their assigned originals differ, \(d_S(u,v)\ge p-i-j\). The tree distance is at most \(2(w+1)-i-j\le p+2r-i-j\) because \(p\le4r-2\).
- If the assigned original agrees and both positions are directly anchored on the main arm, the tree distance is \(|i-j|\le d_S(u,v)\).
- If only \(u\) uses a twig, so \(i\ge r>j\), the ordinary anchor is deeper than the twig attachment. The tree distance is \(3i-j-2r+2\). Its excess over the core lower bound \(i-j\) is \(2i-2r+2\le2r\), since \(i\le2r-1\).
- If both use twigs and have the same assigned original, for distinct vertices order \(i\le j\). Their private twigs lie on the same main arm with attachment-depth difference \(2(j-i)\); the distance is \(3j-i-2r+2\). Its excess over \(j-i\le d_S(u,v)\) is \(2j-2r+2\le2r\). Equal vertices are immediate.

This proves tree isometry for every installed twig, including those attached to the root.

**Threats via the tree.** If a route of length at most \(p\) from a tree position \(z\) to an original vertex \(y\) uses its last length-\(r\) spoke at \(v\), the tree part from \(z\) to \(F(v)\) plus the last core part has budget \(w\). Multiple tree visits need not be considered: tree isometry replaces all excursions between the first and last tree contacts. As \(w<p\), only the one or two original endpoints of the corridor containing \(v\) can be candidates (if \(v\) is original, only \(v\) can be a candidate).
- For the assigned endpoint \(y=e(v)\), the allowed tree ball at \(F(v)\) has radius \(w-i\), exactly one less than its depth. Thus \(z\) must be in the same component of \(T-\{\text{root}\}\). If this is a main-arm component, all such endpoints have that component's label. If it is a root-attached twig, the endpoint belongs to that twig's unique corridor.
- For the other endpoint the last core segment costs \(p-i\); the allowed tree radius is \(i-r\), so the case requires \(i\ge r\). The twig length \(i-r+1\) makes the ball stay strictly inside that single private twig. Thus a fixed tree position can use this exception for at most one corridor vertex.

In particular, from a fixed tree position the routes above can threaten at most two members of \(N_H(x)\) for any robber original \(x\): at most one from the main-arm label and at most one from an exceptional twig (in a root-twig component both types pertain to one corridor, whose endpoints are on opposite shores).

**All cop positions.** For a cop not occupying the original robber position \(x\), there are the following possibilities for short routes to \(N_H(x)\).
1. Routes that do not visit the tree threaten at most one neighbor. Within the core, a \(p\)-ball of an original other than \(x\) meets \(N_H(x)\) at most once by the no-triangle/no-4-cycle argument; a \(p\)-ball of an interior corridor vertex contains at most its two opposite-shore endpoints. A partial spoke exit only reduces that budget.
2. Routes that start on the tree or first exit an interior spoke toward the tree threaten at most two by the fixed-position argument, with any initial spoke cost subtracted.
3. Routes that first start in or enter the core and then visit the tree pay two full spokes, leaving at most \(s\) in total for the first core part, the tree part, and the last core part. Since \(s<p/2\), the other-endpoint exception is impossible on the last corridor: it would cost \(p-i\ge p/2\). Also the first core ball of radius \(s\) around its starting core vertex contains at most one original, since \(2s<p\). Beyond its starting corridor, the only accessible pieces are incident to that one original; every such piece is at distance \(\le s<p/2\) and therefore assigned to that original. On the starting corridor itself, the first anchor lies on one of its two label components or on its unique possible root-attached midpoint twig. So there are at most two main-arm labels and one root twig accessible as first tree contacts. The assigned-endpoint tree ball described above cannot leave the last anchor's root component. Hence at most three neighbors of \(x\) can be threatened by these routes. An original core start has only its one label in this count.

Each cop thus threatens at most six of \(x\)'s original neighbors. With \(6k<q\), select an unoccupied original vertex and start at a safe original neighbor. Thereafter before every cop turn the robber's distance from all cops exceeds \(p\), so no cop can land on it. The robber can again select a safe original neighbor, which is one legal \(p\)-jump away. This proves \(c(G^p)\ge\lceil q/6\rceil\), against unrestricted cops.

## Two-cop endpoint \(p=4r-1\)

Use any fixed assignment of a radius-\(r\) tree anchor to every vertex. Put \(w=p-r\), so \(p+2r=2w+1\); every legal robber jump has anchor displacement at most \(2w+1\). A cop posted at tree vertex \(t\) threatens all anchors within tree distance \(w\) of \(t\).

Root \(T\) arbitrarily and start both cops there. At the start of a stage there is a front cop at \(t\) and a rear cop at its parent (or at the root initially). If capture is available, take it. Otherwise the robber's anchor \(x\) is in a child component of \(T-t\); let \(u\) be the child toward it. Hold \(t\) and move the rear cop to \(u\) in one jump (distance at most 2). If the robber ends at an anchor \(y\) outside the rooted subtree at \(u\) and outside both threatened balls, then \(d_T(t,y)\ge w+1\), hence \(d_T(u,y)\ge w+2\). Also \(d_T(u,x)\ge w\) since \(x\) was safe from \(t\). Their tree route crosses \(u\), so \(d_T(x,y)\ge2w+2\), impossible. A robber ending in a threatened ball is caught next turn. Otherwise \(u\) becomes the new front and \(t\) its rear. The rooted descent is finite. At \(p\ge4r\), the same estimate with only one cop suffices: without retaining the rear, \(d_T(u,y)\ge w+1\), giving a forbidden span \(2w+1>p+2r\).

## Prior art, audit and status

The incidence graph is standard [biaffine geometry](https://www.sciencedirect.com/science/article/pii/S0012365X17301000); the evasion invariant is adapted from Aigner–Fromme as credited by [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf). Compare [González Hermosillo de la Maza–Mohar](https://doi.org/10.1016/j.ejc.2023.103809) for isometric guarding and [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) for hyperbolicity with different capture conventions. The upper proof is an ordinary two-cop moving handoff, not a path-blocking or non-endpoint capture assumption. [Erde v2](https://arxiv.org/html/2611.36721v2) establishes a weaker exponent than the full Meyniel bound. Prior-art coverage is bounded; novelty and priority are not asserted. Self-audited directly in Dot; no independent mathematical review, formal verification, or hosted publication PR.