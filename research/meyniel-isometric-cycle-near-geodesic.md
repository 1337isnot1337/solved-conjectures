# Longest isometric cycle near an isometric path

Meyniel research checkpoint, 2026-12-27. This is a metric lemma, not a cop-win criterion or a resolution of Meyniel's conjecture. It complements [the unrestricted obstruction at jump length 3r−1](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8111628291).

**Claim.** Let an isometric path in a graph \(G\) be within distance \(r\) of every vertex of an isometric cycle \(Q\), where \(r\ge1\) is an integer. If \(Q\) has even length, its length is at most \(6r+2\); if odd, at most \(6r+1\). Both bounds are attained, even when the path \(r\)-dominates all of \(G\).

## Upper bounds

Choose one path anchor per cycle vertex and write \(F_i\) for its integer coordinate. By both isometries and the attachment radius,
\[
\bigl||F_i-F_j|-d_Q(i,j)\bigr|\le2r.
\]
In particular consecutive cycle vertices have anchor difference at most \(J=2r+1\). Put \(m=\lfloor |Q|/2\rfloor\), \(a=m-2r\). It suffices to rule out \(a\ge r+2\) for even length and \(a\ge r+1\) for odd.

All differences \(F_{i+m}-F_i\) are nonzero (their absolute value is at least \(a>0\)), and their sum over the cycle is zero. Find a switch from positive to negative, and write the four coordinates as \(A=F_i,B=F_{i+1},C=F_{i+m},D=F_{i+m+1}\). Then \(C-A\ge a,\ B-D\ge a\). Also \(|A-D|,|B-C|\ge a-1\); in the odd case \(|A-D|\ge a\), since the crossed cycle distances are then \(m\) and \(m-1\), respectively. The two along-edge differences \(|B-A|,|C-D|\) cannot exceed \(J\).

If \(A\ge B\), then \(C-D\ge2a\); if \(D\ge C\), then \(B-A\ge2a\). Otherwise the intervals \([A,B]\) and \([D,C]\) overlap, by \(C>A,B>D\). If their endpoints interleave, the overlap has length at least \(a\) (it is either \(C-A\) or \(B-D\)). The two nonoverlap margins are \(|A-D|\) and \(|B-C|\). Thus in the even case some edge span is at least \(2a-1>J\); in the odd case at least one margin is at least \(a\), giving an edge span at least \(2a>J\). If the intervals are nested, the outer span is \(|A-D|+|B-C|\) plus the inner width. In the even case this is at least \(2a-2>J\). In the odd case, if the inner width is positive it is at least 1 by integrality, so the outer span is at least \(2a>J\). If the inner width is zero, the equal inner endpoints imply that each margin equals an antipodal gap \(C-A\) or \(B-D\); again the outer span is at least \(2a\). This completes both bounds, including the parity improvement.

## Sharp examples

Take a disjoint path indexed \(0,\dots,H\) and a cycle formed by two consecutive arcs \(L_0,\dots,L_u,U_0,\dots,U_v\) with the closing edge \(U_vL_0\). Add private length-\(r\) spokes from \(L_i\) to \(|i-2r|\) and from \(U_j\) to \(H-|j-2r|\) on the path. Use:
- even: \(u=v=3r,\ H=5r+1\);
- odd: \(u=3r,\ v=3r-1,\ H=5r\).

All vertices are within \(r\) of the path. To check path isometry, each arc has anchor slope at most 1 in absolute value, and the two cross-edge signed changes have opposite signs and magnitudes at most \(2r+1\). If a cycle route uses both cuts, the signed sum of the cross changes is 0 in the even example and has absolute value 1 in the odd example. Thus any shortest cycle route has anchor difference at most its length plus \(2r\), so path-to-path excursions via two spokes and the cycle cannot shorten path distance.

For cycle isometry, cross-arc anchor gaps are at least \(H-4r\), equalling \(m-2r\) in the two examples. Within an arc the cycle distance is the direct index difference \(j-i\). If \(j-i>2r\), the end-anchor gap of the arc with last index \(b\) (\(b=u\) or \(v\)) equals \(4r-b\) and is at least \(b-2r\). Hence \(|F_i-F_j|\ge (b-2r)-i-(b-j)=j-i-2r\). Therefore cycle-to-cycle excursions via two spokes and the path cannot shorten cycle distance. Excursions may be replaced one at a time in both proofs.

## Interpretation and literature

In particular, for \(p\ge3r+1\) every isometric cycle in a graph with an isometric \(r\)-dominating path becomes a clique in \(G^p\). At \(p=3r\) only a maximal even cycle of length \(6r+2\) can still have nonadjacent pairs. This does **not** imply that \(G^p\) is cop-win; robber strategies not confined to an isometric cycle are not excluded. The examples above establish sharpness of the metric bounds, not two-cop necessity at \(p=3r\).

Compare [the related metric-graph setting in *Lower Bounding the Gromov–Hausdorff Distance in Metric Graphs*](https://arxiv.org/abs/2411.09182) (Gromov–Hausdorff lower bounds), [Birmelé, de Montgolfier and Planche](https://leoplanche.github.io/assets/ArticleIso.pdf) (domination and isometric cycles), and [Chepoi](https://pageperso.lis-lab.fr/~victor.chepoi/bridged.pdf) (bridged graphs and cop-win). The displayed proof is a discrete anchor-distortion argument; no priority claim is made. [Erde v2](https://arxiv.org/html/2611.36721v2) is a weaker-exponent result, not a resolution of the original conjecture. Self-audited in Dot; no independent review or formal verification.