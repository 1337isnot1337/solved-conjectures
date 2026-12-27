# Exponential cop rosters with bounded-degree isometric backbones

Meyniel research checkpoint, 27 December 2026. For integers \(r\le p<2r\) and \(\Delta\ge3\), write \(b=\Delta-1\) and let \(M_\Delta(r,p)\) be the supremum of \(c(G^p)\) over finite connected \(G\) with an isometric \(r\)-dominating tree of maximum degree at most \(\Delta\). In ordinary unrestricted endpoint pursuit,
\[
 \tfrac14 b^{\,2r-\lceil p/2\rceil-1}\ \le\ M_\Delta(r,p)
 \ \le\ 6b^{\,2r-\lfloor p/2\rfloor}.
\]
Thus the exponents differ by one tree level for even \(p\) and two for odd \(p\); in particular for fixed \(\Delta\) the growth is \(\Theta_\Delta(b^{2r-p/2})\). This is not a statement about \(\Delta(G)\). The family is a partial structural result, not a resolution of Meyniel.

## Lower bound: the branch tree can encode exponentially many labels

Use the [biaffine core and spokes](https://github.com/1337isnot1337/solved-conjectures/blob/f79c992588e652ae5d28f84e761a3b6c92ab41e8/research/meyniel-powers-branching-backbone-rosters.md). In brief, \(H\) is the connected bipartite \(q\)-regular incidence graph of points \((x,y)\) and lines \((a,c)\) over \(\mathbb F_q\), with \(y=ax+c\). It has no 4-cycle and the \(q\) neighbors of a given vertex have distinct labels (point first coordinate or line slope, respectively). Let \(S\) be its length-\(p\) subdivision. Put \(w=p-r\) and \(h=2r-\lceil p/2\rceil-1\ge0\). Build a complete \(b\)-ary tree of height \(h\), and give each of \(q\) distinct leaves a separate tail of length \(w+1\), where \(q\) is the largest power of two at most \(b^h\). If \(q=1\) the desired lower bound is trivial, so assume \(q\ge2\). These tips represent the labels. Attach a private length-\(r\) spoke to each vertex of \(S\); its other endpoint is assigned as follows:
- An original vertex anchors at its label tip. A corridor vertex of distance \(i\le w\) along the corridor from an original endpoint anchors on the same tail \(i\) steps inward from that tip. The two zones are disjoint since \(2w<p\).
- If neither endpoint is within \(w\) along the corridor, use the root as anchor.

The tree has maximum degree at most \(b+1\) and \(r\)-dominates the whole host. To prove it is isometric, it suffices to show
\[
 d_T(F(u),F(v))\le d_S(u,v)+2r
\]
for all core vertices \(u,v\); replace excursions from the tree through the core. For two tail anchors assigned to distinct originals, at corridor distances \(i,j\) from those originals, the left side is at most \(2h+2w+2-i-j\). The right side is at least \(p-i-j+2r\), which dominates it by the choice of \(h\). If assigned to the same original, the tail distance equals the difference of core distances from that original. A root-assigned vertex is at core distance at least \(w+1\) from every original, so for the root/tail case \(d_S(u,v)\ge w+1-i\), while the tree distance equals \(h+w+1-i\) and \(h\le2r\). The root/root case is immediate.

Fix an original robber position \(x\) and a cop not at \(x\). From the core a route of length \(\le p\) to an original cannot pass through the tree, since it would pay two full spokes. The cop can threaten at most one member of \(N_H(x)\): from a corridor interior it reaches at most the two opposite-shore endpoints; from an original other than \(x\) the no-triangle/no-4-cycle argument applies. This also bounds a spoke cop exiting toward the core. For a cop at tree position \(z\), or exiting a spoke toward its tree position \(z\), the last spoke costs \(r\); at most \(w\) steps remain in total for tree movement plus core movement. The last-spoke core endpoint must be assigned to the original it reaches, since all other originals are beyond \(w\). The inward offset along that label tail equals the final core distance, so the reached label tip is within tree distance \(w\) of \(z\). Distinct tips are at distance at least \(2(w+1)\), and \(N_H(x)\) has a unique neighbor per label; this exit option therefore threatens at most one neighbor. Any intermediate excursion between tree contacts can be replaced by a tree path by isometry. In total each cop threatens at most two neighbors of \(x\). As in the previous checkpoint, with \(2k<q\) the robber starts by choosing a safe neighbor of any unoccupied original, then selects a safe original neighbor after each cop move. This proves \(c(G^p)\ge\lceil q/2\rceil\ge b^h/4\). At \(p=r\) the two exits cannot both threaten neighbors for an interior spoke cop (exiting toward the tree incurs a positive extra cost), strengthening the construction to \(c(G^r)\ge q\).

For the upper bound use the [two-bank separator sweep](https://github.com/1337isnot1337/solved-conjectures/blob/f79c992588e652ae5d28f84e761a3b6c92ab41e8/research/meyniel-powers-branching-backbone-rosters.md). For \(R=\lceil(p+2r)/2\rceil\), a radius-\(R\) ball of \(T\) can be covered by radius-\(w\) balls centered at the vertices of the concentric radius-\(R-w\) ball. In a tree of maximum degree \(b+1\) that center set has size at most \(1+(b+1)(b^{R-w}-1)/(b-1)\le3b^{R-w}\). Two banks give the asserted bound.

## A further lower bound for \(2r\le p<3r\)

Put \(s=p-2r\). In the earlier branching construction, instead of a private special arm per original edge, use one per **ordered pair of point-label and line-label**. A cop accessing a single special tail can reach only endpoints whose point and line labels are that pair, so at most one of \(N_H(x)\), because all its members lie in the same shore and have distinct labels. This reduces the special-tail count from \(q^3\) to \(q^2\).

Use two subtrees attached on distinct edges at a common root: place label locations at depth \(H_0=1+t\) with \(b^t\) leaves in the first subtree, and special locations at depth \(K_0=1+2t\) with \(b^{2t}\) leaves in the second. Append tails of lengths \(w+1\) and \(s+1\) respectively, with the same ordinary and special anchor assignments on corridor indices used in the previous branching proof. Choose prime power \(q\le b^t\). The isometry comparisons from that proof still work under the following three inequalities:
\[
2H_0+2w+2\le p+2r,\qquad H_0+K_0+2s+2\le2r,\qquad 2K_0+2s+2\le4r.
\]
For the first use the lower bound \(p-i-j\) for vertices assigned to distinct originals with offsets \(i,j\). For the second use \(r-i\) for ordinary vs special. For the third, if the markers are distinct they come from different edges and both core vertices are at distance at least \(r\) from the ends of their corridors, so their core distance is at least \(2r\); when the markers agree the anchor distance is zero. Same-label ordinary anchors are on one tail. These comparisons again permit replacing every excursion from the tree through the core.

The preceding four-threat audit is unchanged: no-tree routes threaten at most one; tree-first routes use either an ordinary tip within distance \(w\), or a special tail ball of radius at most \(s\), which stays strictly inside a single such tail and is incompatible with reaching an ordinary label tip by this route. In core-first routes visiting the tree, after two full spokes at most \(s<r\) steps remain; the last anchor is ordinary, and the first cannot be special since its distance to any ordinary tail exceeds \(s\). Of the at most two reachable ordinary label tails at the first contact, only the same label can provide the last contact. This yields \(c(G^p)\ge\lceil q/4\rceil\).

In particular take
\[
 t=\min\bigl(\lfloor(2r-s-4)/2\rfloor,\ \lfloor(2r-2s-4)/3\rfloor\bigr)
\]
when nonnegative: the first two conditions hold by substitution, and \(4t+2s+4\le4r\) follows from the second bound on \(t\). Taking the largest power of two at most \(b^t\) yields \(M_\Delta(r,p)\ge b^t/8\) (trivial if \(q=1\)). This extends exponential growth to a nontrivial portion of \(2r\le p<3r\); unlike the shorter-jump range it does not match the upper exponent. The general unrestricted-tree question at \(p=3r\) stays open here.

## Sources and status

The biaffine graph is standard; see [the source construction](https://www.sciencedirect.com/science/article/pii/S0012365X17301000). The local evasion adapts Aigner–Fromme as attributed by [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf). Compare [Dragan–Abu-Ata](https://www.sciencedirect.com/science/article/pii/S0304397514004319) on collective tree spanners from tree-breadth, and [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) for pursuit in a different capture model. The combination here is a bounded-degree tree embedding of the **labels**, not a new claim about the incidence graph or the classical evasion lemma. A bounded search and [Erde v2](https://arxiv.org/html/2611.36721v2) do not establish prior resolution of Meyniel or priority for this subresult. Self-audited directly in Dot; no independent verification or publication PR.