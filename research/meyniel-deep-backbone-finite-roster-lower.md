# A finite-regime lower bound for deep tree backbones

Meyniel research, 27 December 2026 UTC. Let \(G\) have an isometric \(r\)-dominating tree with a spine path at tree distance at most \(h\) from all tree vertices. Write \(M(r,h,p)\) for the supremum of the ordinary endpoint cop number on \(G^p\) in this class. For integers \(r<h\) and \(R=r+h\le p\le4r-2\), I obtain the bounds
\[
 M(r,h,p)=\Omega\!\left(1+\frac{4r-p-2}{p-R+1}\right),
 \qquad M(r,h,p)=O\!\left(1+\frac{R}{p-R+1}\right).
\]
The constants are absolute. In particular the order is sharp throughout \(r<h\le(3-\varepsilon)r\) for fixed \(\varepsilon>0\), with constants allowed to depend on \(\varepsilon\): \(4r-R=(4r-p-2)+(p-R)+2\). The two bounds can still differ substantially near \(h=3r\). This complements the [exact finiteness threshold](https://github.com/1337isnot1337/solved-conjectures/blob/dccdd27be454ee5c7bbcf1a952c4c820cbdae10e/research/meyniel-bounded-depth-backbone-finiteness.md), which gave the sharp finite order for \(h\le r\), and does not settle Meyniel's conjecture.

## Construction

Let \(L=4r-p-2\), \(w=p-R\), and \(g=2w+1\). The upper bound follows from the previous dominating-path sweep with path radius \(R\). For the lower bound it suffices to consider
\[
 2R>p+\lfloor p/2\rfloor .
\]
If this fails, \(R\le3p/4\), while \(4r<2R\), so \(L< p/2\) and the expression in the lower bound is bounded by an absolute constant. Likewise if \(\lfloor L/g\rfloor+1<2\), the trivial lower bound one suffices. Otherwise choose a power of two \(q\) between \((\lfloor L/g\rfloor+1)/2\) and \(\lfloor L/g\rfloor+1\).

Let \(H\) be the standard connected \(q\)-regular biaffine incidence graph with no 4-cycle, whose point labels are first coordinates and whose line labels are slopes. The open neighbors of each original contain each label exactly once. Subdivide all edges of \(H\) to length \(p\), giving a core \(S\). On a separate spine, put one length-\(h\) arm at each of the coordinates \(0,g,\ldots,(q-1)g\), one per label; use just the path between the extreme coordinates. Each vertex \(v\) of \(S\) is assigned its nearest original \(e(v)\) on its corridor, breaking a tie arbitrarily (an original assigns itself); put \(i=d_S(v,e(v))\le\lfloor p/2\rfloor\). Use the arm for the label of \(e(v)\). For \(i<r\) choose an anchor on the arm at depth \(h-i\) from the spine. For \(i\ge r\) attach a private twig at depth \(a_i=\max(0,h+r-1-2i)\) of length \(i-r+1\) and use its tip. In the latter case the tip has depth \(D_i=\max(h-i,i-r+1)\); in the former \(D_i=h-i\). All depths are at most \(h\), since \(p\le4r-2\) gives \(i-r+1\le r<h\). The arms and twigs with the spine form \(T\). Add a private length-\(r\) spoke from every core vertex to its anchor \(F(v)\). The tree \(r\)-dominates the resulting graph.

## Isometry

It suffices to show \(d_T(F(u),F(v))\le d_S(u,v)+2r\), allowing any tree-to-tree excursion to be replaced by a tree segment. Write \(i,j\) for the assigned distances of \(u,v\). If their assigned originals differ then \(d_S(u,v)\ge p-i-j\) because distinct originals are at least \(p\) apart. The anchor depths are at most \(h-i+E\) and \(h-j+E\), where \(E=p-R+1\), using \(2i,2j\le p\). Consequently the tree distance is at most
\[
 L+2h-i-j+2E=p+2r-i-j.
\]
If the assigned originals coincide, \(d_S(u,v)\ge|i-j|\). For two non-twig anchors the tree distance is exactly \(|i-j|\). For a twig of index \(i\ge r\) and a non-twig anchor of index \(j<r\), the latter lies deeper than the twig attachment. Their distance exceeds \(i-j\) by \(h-a_i-r+1\le2i-2r+2\le2r\). For two distinct private twigs with \(i\le j\), the attachment depths differ by at most \(2(j-i)\); including the twig lengths their total distance exceeds \(j-i\) by at most \(2j-2r+2\le2r\). Equal vertices need no estimate.

## Threat count and evasion

Fix an original robber vertex \(x\). From a tree position \(z\), consider a route of length at most \(p\) to an original, with its last spoke at \(v\). The residual tree-plus-core budget after paying for the spoke is \(p-r<p\). Thus the only possible originals are the two corridor endpoints of \(v\), or \(v\) itself if original. For the assigned endpoint the final core distance is \(i\). If \(z\) has a different spine coordinate from the label arm, tree distance to \(F(v)\) includes \(D_i\) and the spine displacement. Since \(D_i+i\ge h\), the label coordinate is at distance at most \(w\) from the projection of \(z\). The same-coordinate case also satisfies this coordinate condition. Such labels have separation \(g>2w\), so at most one member of \(N_H(x)\) is threatened this way. For the unassigned endpoint the final core distance is \(p-i\), leaving tree radius \(i-r\) around \(F(v)\). This is impossible for \(i<r\); otherwise that ball stays strictly inside the private twig of \(v\), whose length is \(i-r+1\). A fixed \(z\) can be in at most one such twig, hence there are at most two threatened neighbors of \(x\) in total from tree-first routes. Tree isometry justifies collapsing any earlier excursions between tree contacts.

Routes starting in the core that visit the tree and return to the core pay for two full spokes, leaving a total residual budget \(s=p-2r<p/2\). They cannot reach the unassigned endpoint on the final corridor. If the first and last tree contact have different labels, their tree segment includes both anchor depths; together with the final core distance, the cost is at least
\[
 (h-\lfloor p/2\rfloor)+h > p-2r=s,
\]
by the parameter condition. Thus only labels accessible at the first tree contact matter. From a core position the core \(s\)-ball meets at most one original, and any corridor pieces accessible after reaching that original are assigned to it because \(s<p/2\). On the starting corridor there are at most two labels, and the possible reachable original is already one of its endpoints. When starting at an original only its own label is accessible. Core-first routes via the tree therefore threaten at most two neighbors.

Routes staying off the tree threaten at most one neighbor of \(x\) for a cop not on \(x\): the original \(p\)-ball of another original consists of itself and its neighbors, and the graph has no triangles or 4-cycles; an interior corridor position reaches at most its original endpoints, which are on opposite shores. Starting inside a spoke, the cop can first exit at either end, at an extra cost; the three bounds above still apply to their respective route types. So any cop not on \(x\) threatens at most five members of \(N_H(x)\). With \(5k<q\), start from an unoccupied original as a reference and choose a safe original neighbor. At every safe robber position no cop can land on the robber on its next move. The robber then again selects a safe original neighbor, a legal jump along one subdivided corridor. Hence \(M(r,h,p)\ge\lceil q/5\rceil\). The choice of \(q\) gives the asserted order of the lower bound, including the trivial regimes.

## Scope and prior art

This modifies the [star of rooted arms and private twigs](https://github.com/1337isnot1337/solved-conjectures/blob/6d123988493860099f60ec1a5cc739ad75ba0b52/research/meyniel-tree-backbone-finiteness-threshold.md) by giving labels separate positions along one spine and allowing near-midpoint twigs rooted on that spine. The underlying [biaffine incidence model](https://www.sciencedirect.com/science/article/pii/S0012365X17301000) and the local evasion method (Aigner–Fromme, credited in [Frankl 1987](https://www.renyi.hu/~pfrankl/1987-2.pdf)) are classical. Targeted primary-source checks distinguished [the weak-exponent result of Erde](https://arxiv.org/html/2611.36721v2) and [pursuit variants on hyperbolic graphs](https://arxiv.org/abs/1308.3987) from the ordinary game here. The source check did not establish priority. This is a self-audited family result; no independent review, formal verification or publication PR.
