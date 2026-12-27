# Sharp one-cop threshold for even additive defect on a dominating path

Meyniel research, 27 December 2026 UTC. A path \(P=v_0\ldots v_D\) in a finite connected graph \(G\) has additive defect at most \(\delta\) if \(d_G(v_i,v_j)\ge |i-j|-\delta\) for all its indices. Call \(P\) \(r\)-dominating if every vertex of \(G\) is within distance \(r\) of it. For integers \(r\ge1\) and \(0\le k\le r+1\), among graphs with an \(r\)-dominating path of defect at most \(2k\), the least universal power threshold for one cop is
\[
 3r+k.
\]
That is, all powers with exponent at least \(3r+k\) are cop-win, and at power \(p=3r+k-1\) some graph in the class needs exactly two cops. For an odd defect \(2k+1\) in the same range of \(k\), the threshold is either \(3r+k\) or \(3r+k+1\); this note does not close that gap. This is an ordinary game on the power, not a resolution of Meyniel on arbitrary graphs.

## Construction

The [slab sweep](https://github.com/1337isnot1337/solved-conjectures/blob/99572b69ba499d7d753cb12257e87aecb1ccbc6a/research/meyniel-path-backbone-exact-one-cop-threshold.md) gives the upper at \(p\ge 3r+\lceil\delta/2\rceil\): for an advancing cop step of length \(d\), the sums of the two distances from the old and new posts to the respective safe endpoints of an alleged escape are at most \(p+d+2r\) if an anchor of a shortest jump route meets the slab, or \(p+4r+\delta+2-d\) if an edge skips the slab. Choosing \(d=p-2r+1\) makes both sums at most \(2p+1\).

For the lower bound take \(B=r+k,\ s=B-1,\ M=r+s,\ p=2r+s,\ D=2r+2B+s\). Put a cycle \(Q=L_0,\ldots,L_p,U_0,\ldots,U_p\) in this cyclic order, disjoint from a path \(P\) of length \(D\). Add private length-\(r\) spokes from \(L_i\) to coordinate \(f(i)\) of \(P\), and from \(U_i\) to \(D-f(i)\), where \(f(i)=M-i\) for \(i\le M\) and \(f(i)=i-M-1\) for \(i>M\). Then \(P\) \(r\)-dominates the graph. The spoke map within each arc is 1-Lipschitz, \(f(0)=M,\ f(p)=r-1\), and the arc images are disjoint.

## Global defect audit

The two cycle edges between arcs have intervals of spoke coordinates \([r-1,D-M]\) and \([M,D-r+1]\) on the path. They both contain the interval \([M,D-M]\), of length \(D-2M=B+1\), and each has length \(2B+1\). Put a length \(2k\) subinterval inside this overlap, possible since \(k\le r+1\) means \(2k\le B+1\). Let \(\phi\) be the nondecreasing path coordinate that contracts just this subinterval to a point and keeps unit slope elsewhere. It is 1-Lipschitz on the path and loses at most \(2k\) between any two coordinates. Each inter-arc edge has contracted coordinate jump \(2B+1-2k=2r+1\), and within each arc consecutive contracted coordinates differ by at most one.

Any shortest path in the isolated cycle uses at most one inter-arc edge: using both requires at least \(p+2\) edges, beyond the cycle diameter \(p+1\). Consequently contracted coordinate difference for two cycle vertices is bounded by their cycle distance plus \(2r\). A path-to-path excursion through the cycle uses two length-\(r\) spokes and a cycle segment, so its length pays for the contracted-coordinate difference. Ordinary path segments also pay for the contracted difference. Applying the triangle inequality in contracted coordinates to an entire route between path vertices proves \(d_G(v_i,v_j)\ge|\phi(i)-\phi(j)|\ge |i-j|-2k\). In particular repeated excursions do not accumulate separate allowances. The defect is exactly \(2k\), since each inter-arc edge with its two spokes connects path coordinates at gap \(2B+1=2r+1+2k\) by a route of length \(2r+1\).

## Audit of the evasion and two-cop upper

The cycle is isometric in \(G\). Between different arcs a path excursion costs at least \(2r+D-2M=2r+s+2=p+2\). Between two vertices on the same arc at index gap at most \(2r\) the two spokes alone pay for that gap; for index gap \(j-i>2r\), the anchor gap is at least \(s+1-i-(p-j)=j-i-2r+1\), by the endpoint values and the slope bound. Replace excursions separately.

Here are the checks extending the [spoked-cycle evasion proof](https://github.com/1337isnot1337/solved-conjectures/blob/859258c78a3c782d0b71d3bf91d2271e93b684c4/research/meyniel-bounded-depth-backbone-sharp-threshold.md) to the present range \(B>r\). For a cop on the \(L_i\) spoke at distance \(1\le e\le r\) from \(L_i\), including the attached path vertex, set \(A_i=|f(i)-f(p)|,\ C_i=|f(i)-f(0)|\). A vertex \(U_j\) is out of range if
\[
 j\in[0,p]\cap[i-e,i+e]\cap[s+e-A_i,\ 2r+1-e+C_i],
 \qquad f(i)+f(j)\le 2r+2B-e-1 .
\]
Through \(L_i\) the route costs at least \(e+p+1-|j-i|\). Through the path and a final lower-arc spoke, use the slope bound to get \(2r-e+\min(A_i+j+1,C_i+p+1-j)\). Through a final upper-arc spoke the bound is \(2r-e+D-f(i)-f(j)\). These last two estimates do not assume path isometry. Before a route from the path first reaches the target cycle arc, all completed excursions stay on the other arc and can be replaced by path segments at no extra cost, by its 1-Lipschitz spoke map. After first reaching the target arc, it may finish along the same cycle arc at no extra cost, by cycle isometry. The first entry to the target arc therefore comes either via one of its spokes or via a cut after entering the opposite arc. The slope bound on each arc gives the two stated estimates for these alternatives.

For the candidate \(U_j\) with \(i\le M\), choose \(j=i+e-1,i+e\); if \(i>M\), choose \(j=i-e,i-e+1\). These are valid indices because \(M+r=p\) and \(M+1\ge r\). The interval conditions follow from \(i+A_i\ge s+1,\ C_i=i\) in the first case and \(A_i=p-i,\ i\le2r+C_i\) in the second. The sum condition follows from \(2M-e+1=2r+2B-e-1\) when both indices are on the descending piece, \(2r-e-1\) on the increasing piece, and \(e-1\) when the pieces differ. Reflection handles upper spokes.

At an unattached path coordinate \(M<z<D-M\), reflect so \(z\ge D/2\). If \(s=0\), choose lower indices \(j=r,r+1\). Otherwise put \(K=\min(M,2r+2B-z)\) and choose \(j=K-1,K\). In both cases \(j\ge r,\ j\le2r+2B-z\) and \(z-f(j)>r+s\): for \(K=M\) use \(z\ge r+B+s/2\), and otherwise \(z+j\ge2r+2B-1\). Direct lower entry costs at least \(r+z-f(j)>p\); upper entry followed by a cut costs at least the smaller of \(r+D-M-z+p-j+1\) and \(r+D-(r-1)-z+j+1\), both greater than \(p\). The preceding route simplification applies here too. The remaining posts on \(Q\) have their antipode out of range. Thus, from a safe position, the cycle robber can always stay or move to a safe next vertex: an off-cycle post leaves two choices, and for an on-cycle post its antipode cannot be the antipode of the robber unless the cop just landed on the robber, which prior safety forbids. Starting safely is possible by the same threat bounds.

Finally the two-cop trailing-band upper extends to a path with additive defect \(\delta\): safe anchor displacement is bounded by \(p+2r+\delta\), and the proof is unchanged if the band has length \(4r-p+\delta\) instead of \(4r-p\). Here \(p=3r+k-1,\ \delta=2k\), so the band length is \(r+k+1\), at most the single post spacing \(2(p-r)+1=4r+2k-1\). Two posts suffice, giving exactness for the lower example.

## Sources and status

Related primary sources: [Chiniforooshan](https://doi.org/10.1002/jgt.20291) (minimum-distance caterpillars), [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) (different pursuit and capture conventions), [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf), and [Erde v2](https://arxiv.org/html/2611.36721v2) on weak rather than full Meyniel. The closest construction used here is the cited spoked-cycle campaign note. Priority is not established; this bounded class result is self-audited, not independently reviewed or formally verified, and is not in a hosted publication PR.
