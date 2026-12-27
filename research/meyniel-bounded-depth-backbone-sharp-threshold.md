# Sharp one-cop threshold for a path with bounded-depth branching

Meyniel research checkpoint, 27 December 2026 UTC. Let \(r\ge1\) and \(h\ge0\) be integers. Suppose \(G\) has an isometric \(r\)-dominating tree \(T\) containing a path \(P\) such that every vertex of \(T\) is within tree distance \(h\) of \(P\). The sharp universal **one-cop threshold** in ordinary pursuit on \(G^p\) is
\[
 p_*(r,h)=3r+\min(h,r).
\]
One cop suffices for all \(p\ge p_*\); at \(p=p_*-1\) there are examples needing exactly two cops. This interpolates between the [path endpoint](https://github.com/1337isnot1337/solved-conjectures/blob/99572b69ba499d7d753cb12257e87aecb1ccbc6a/research/meyniel-path-backbone-exact-one-cop-threshold.md) and the [tree endpoint](https://github.com/1337isnot1337/solved-conjectures/blob/d5f2601289c57d45cec823e61fc68287b7981946/research/meyniel-tree-backbone-exact-two-cops.md). It does not resolve Meyniel.

## Upper bound with partial cancellation

If \(h\ge r\), use the previous one-cop tree sweep at \(p\ge4r\). Otherwise anchor each \(v\in G\) to some \(A(v)\in T\) within \(r\). Write \(f(v)\) for the index on \(P\) of the tree projection of \(A(v)\), and \(b(v)\le h\) for its depth off \(P\). Thus \(d_G(t,v)\le |t-f(v)|+h+r\) for any post \(t\in P\). Start at the left endpoint. At each uncaptured stage put \(w=p-r-h\) and advance from \(t\) to \(u=t+d\), \(d=r-h+1\), maintaining that the safe current robber has \(f(x)\ge t+w+1\). For \(p\ge3r+h\), \(w\ge2r\), so the step is legal and the new post exists.

An alleged escaping jump \(x\to y\), of length \(\ell\le p\), has \(f(y)\le u-w-1<t\), with \(f(x)>u\). Take a shortest route from \(y\) to \(x\). If it contains \(z\) with \(f(z)\in[t,u]\), then the two distances \(d_G(t,x)+d_G(u,y)\) sum to at most \(\ell+d+2r+2h\le p+3r+h+1\). Otherwise the route uses an edge \(zz'\) with \(f(z)<t<u<f(z')\). Since the tree anchors project to distinct points, their distance is exactly
\[
 f(z')-f(z)+b(z)+b(z')\le 1+2r.
\]
The term \(b(z)+b(z')\) now cancels the off-path costs of reaching this edge from the two posts. The overlap in the routes to \(x,y\) adds just the crossed edge, giving a sum at most \(\ell+4r+2-d\le p+3r+h+1\). This is at most \(2p+1\), incompatible with both endpoints being out of range of their corresponding cops' posts. Surviving robber anchors therefore remain to the right, and the sweep wins.

## Sharp examples

It is enough to take \(0\le h\le r\); the \(h=r\) example also works for larger allowed \(h\). Set
\[
 R=r+h,\qquad B=r-h,\qquad s=B-1,\qquad p=2R+s=3r+h-1,
 \qquad M=R+s,\quad D=2R+2B+s .
\]
In particular \(-1\le s\le R-1\). Construct a path of length \(D\) and a disjoint cycle \(Q=L_0,\ldots,L_p,U_0,\ldots,U_p\) in this order. Join every cycle vertex by a private spoke of length \(R\) to path coordinate \(f(i)\) for \(L_i\) and \(D-f(i)\) for \(U_i\), where
\[
 f(i)=\begin{cases}M-i&i\le M,\\ i-M-1&i>M.\end{cases}
\]
The proposed tree \(T\) consists of the path and the first \(h\) edges of each spoke measured from the path. It is \(h\)-close to its path and \(r\)-dominates all of \(G\).

**Isometries.** The endpoint values of \(f\) are \(M\) and \(R-1\), with difference \(s+1\); \(f\) is 1-Lipschitz within an arc. The two inter-arc jumps in the anchor coordinates are opposite signed increments of magnitude \(2B+1\). Hence for any two cycle vertices their anchor gap is at most their cycle distance plus \(2B\) (on a shortest route using both cuts the increments cancel). In \(T\) their tooth-tip distances add at most \(2h\) to that gap, whereas an excursion via \(Q\) pays \(2(R-h)=2r\) plus its cycle distance. Since \(2B+2h=2r\), replacing excursions cannot shorten \(T\). Conversely \(Q\) is isometric: opposite arcs have anchor gap at least \(D-2M=2B-s=s+2\), so adding \(2R\) covers even the antipodal distance \(p+1\). Within an arc \(i\le j\), if \(j-i>2R\), the endpoint gap and slope bound give \(|f(i)-f(j)|\ge s+1-i-(p-j)=j-i-2R+1\); smaller distances are immediate. Thus excursions through the path and two full spokes do not shorten cycle distances. In the power \(Q^p\) is complete minus antipodal pairs.

**Evasion on \(Q\).** We show each off-cycle post leaves at least two cycle vertices at distance \(>p\); then a robber on \(Q\) can always jump to a safe vertex since only its antipode is unreachable. If the cop ends on \(Q\), use its antipode, which is reachable since the cop could not land on the robber's previously safe position.

For a cop on the \(L_i\) spoke at distance \(1\le e\le R\) from \(L_i\), including the path anchor at \(e=R\), put \(A_i=|f(i)-f(p)|\), \(C_i=|f(i)-f(0)|\). It is sufficient to choose \(U_k\) with
\[
 k\in[0,p]\cap[i-e,i+e]\cap[s+e-A_i,\ 2R+1-e+C_i],
 \qquad f(i)+f(k)\le 2R+2B-e-1 .
\]
Indeed the \(L_i\) exit costs at least \(e+p+1-|k-i|\). Via the path exit and any last lower-arc spoke, the route costs at least \(2R-e+\min(A_i+k+1,C_i+p+1-k)\) by the within-arc slope bound and the two cuts. Via a last upper-arc spoke it costs at least \(2R-e+D-f(i)-f(k)\), using \(|f(j)-f(k)|\le|j-k|\) for its last upper spoke index \(j\). Each displayed condition makes the corresponding bound \(>p\). Reflection gives the upper-spoke case.

If \(i\le M\), choose \(k=i+e-1,i+e\). Both satisfy the interval constraints: \(i+A_i\ge s+1\) by the left endpoint value, \(C_i=i\), and \(e\le R\). They are valid indices since \(M+R=p\). If also \(k\le M\), the sum of the two \(f\)-values is at most \(2M-e+1\le 2R+2B-e-1\) by \(s=B-1\); if \(k>M\), that sum is at most \(e-1\). If \(i>M\), choose \(k=i-e,i-e+1\). They are valid since \(i\ge M+1\ge R\), and the lower interval bound uses \(A_i=p-i\) and \(e\le R\). The upper one uses \(i\le 2R+C_i\), which follows from \(C_i=2M+1-i\) and \(i\le p\). When \(k>M\) the sum is at most \(2R-e-1\) by \(f(i)\le R-1\); when \(k\le M\) it is at most \(e-1\). These bounds give the required two safe cycle vertices.

For an unattached path position \(M<z<D-M\), reflect to assume \(z\ge D/2\). There is no such integer if \(s=-1\). If \(s=0\) use \(k=R,R+1\); if \(s\ge1\) put \(K=\min(M,2R+2B-z)\) and use \(k=K-1,K\). In both cases \(k\ge R\), \(k\le2R+2B-z\), and \(z-f(k)>R+s\). For \(s=0\) this follows from \(f(R)=f(R+1)=0\); for \(s\ge1\) use \(z\ge R+B+s/2\) when \(K=M\), and \(z+k\ge2R+2B-1>2R+2s\) otherwise. Via a last lower spoke the distance to \(L_k\) is at least \(R+z-f(k)>p\). Via an upper spoke and the cut at \(L_p\) it is at least \(R+(D-M-z)+(p-k+1)>p\), while via the cut at \(L_0\) it is at least \(R+(D-(R-1)-z)+(k+1)>p\). The slope bound allows the upper-cut estimates even if the final spoke enters the opposite arc away from the cut endpoint. Thus both chosen \(L_k\) are safe. This covers all cop posts and proves \(c(G^p)\ge2\).

To see **exactly** two for these witnesses, the original path in the construction \(R\)-dominates \(G\); if \(B\ge1\) then \(p=2R+B-1\ge2R\) and the known two-cop path sweep applies. If \(B=0\) then \(h=r\) and \(p=4r-1\), so use the universal two-cop tree bound.

## Literature and status

Compare [Chiniforooshan's minimum-distance-caterpillar approach](https://doi.org/10.1002/jgt.20291), [isometric guarding](https://doi.org/10.1016/j.ejc.2023.103809), and [hyperbolicity and pursuit](https://arxiv.org/abs/1308.3987). The lower construction extends the previous spoked-cycle proof by separating the two metric allowances \(R\) and \(B\); the cited literature does not supply a priority determination for this threshold. [Erde v2](https://arxiv.org/html/2611.36721v2) remains a weaker universal bound than Meyniel's square-root statement. Self-audited in Dot, without independent mathematical review, formal verification or hosted publication PR.