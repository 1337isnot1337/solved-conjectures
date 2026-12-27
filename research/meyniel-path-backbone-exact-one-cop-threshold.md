# Exact one-cop threshold near an isometric dominating path

Meyniel research, 27 December 2026 UTC. Let \(G\) be finite and connected with an isometric \(r\)-dominating **path**, for an integer \(r\ge1\). Then \(G^p\) is cop-win for every \(p\ge3r\). Combined with the earlier lower examples and two-cop sweep, the worst-case ordinary cop number is **exactly two for \(2r\le p\le3r-1\)** and exactly one for \(p\ge3r\). This improves the old \(4r\) one-cop upper bound and gives a different threshold from [the tree-backbone class](https://github.com/1337isnot1337/solved-conjectures/blob/d5f2601289c57d45cec823e61fc68287b7981946/research/meyniel-tree-backbone-exact-two-cops.md). It is not a solution of Meyniel's conjecture.

## One cop: cross an interval rather than a single edge

Index the path from \(0\) to \(D\), and choose a path anchor \(a(v)\) for each graph vertex \(v\), at distance at most \(r\). For consecutive vertices \(v,v'\) of any base-graph walk, isometry gives
\[
 |a(v)-a(v')|\le 1+d_G(v,a(v))+d_G(v',a(v'))\le 2r+1.
\]
Put \(w=p-r\) and let the cop start at path index 0. At each turn, capture immediately if possible. Otherwise, maintain that the robber \(x\) has anchor at least \(t+w+1\) when the cop is at \(t\); this holds initially and will be preserved in every uncaptured state. Move the cop from \(t\) to \(u=t+r+1\). This move is legal (\(r+1\le p\)), and \(u\) exists because the safe right-side anchor is at least \(t+w+1\) and \(w\ge2r\).

Suppose that after this move the robber can jump to \(y\), with \(\ell=d_G(x,y)\le p\) and anchor at most \(u-w-1\), and yet remain safe from \(u\). Such a \(y\) lies to the left of \(t\) in anchor coordinates, while \(x\) is to the right of \(u\). Follow a shortest base-graph route from \(y\) to \(x\); this is only a metric witness, not a constraint on the actual endpoint moves. Write \(d=u-t=r+1\).
- **Route has a vertex \(z\) anchored in \([t,u]\).** Access \(z\) from either cop post via its path anchor. Then
\[
 d_G(t,x)+d_G(u,y)\le d+2r+\ell\le p+3r+1.
\]
Here the two path-index differences sum to \(d\), and the two parts of the shortest route through \(z\) sum to \(\ell\).
- **Route skips the interval in its anchor sequence.** There is an edge \(z z'\) in the route, oriented from \(y\) to \(x\), whose anchors \(c,c'\) satisfy \(c<t<u<c'\). Estimate access from \(t\) to \(x\) using \(c,z\) and from \(u\) to \(y\) using \(c',z'\). The two path-index differences now sum to \(c'-c-d\), and the two parts of the shortest route overlap in exactly the edge \(zz'\). Thus
\[
 d_G(t,x)+d_G(u,y)
 \le c'-c-d+2r+\ell+1
 \le p+4r+2-d=p+3r+1.
\]

Since \(p\ge3r\), both estimates contradict the two endpoint safety conditions, which give a sum of at least \(2p+2\). Every vertex anchored in \([u-w,u+w]\) is threatened from \(u\), so a surviving robber must have anchor \(>u+w\). That is the inductive invariant. The cop advances by \(r+1\) after each uncaptured stage and cannot run out of path before capture. From this start capture takes at most \(\lfloor D/(r+1)\rfloor+1\) cop turns (the argument may finish earlier).

## Sharpness across the two-cop interval

For \(p=2r\), use the cycle \(C_{4r+2}\) and either length-\((2r+1)\) semicircle as the isometric \(r\)-dominating path. Its power is the complete graph minus antipodal pairs and needs two cops. This includes \(r=1\). For \(2r<p\le3r-1\), the previously proved [spoked-cycle family](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8111628291) needs two unrestricted cops at every \(p=2r+s,\ 1\le s\le r-1\). The earlier [two-cop sweep](https://github.com/1337isnot1337/solved-conjectures/blob/8147bafda6ae75115c55fe2c18bbe364381a6c5d/research/meyniel-powers-dominating-geodesic-roster.md) gives the upper bound on the entire interval.

## Stability under additive path distortion

The same proof applies when the \(r\)-dominating path obeys \(|i-j|-\delta\le d_G(v_i,v_j)\) for all path indices (and \(d_G\le |i-j|\) holds automatically). For example, the nonnegative integer \(\delta=D-d_G(v_0,v_D)\) works by the triangle inequality with the two end segments. In the skipped-interval case use anchor jump bound \(2r+1+\delta\). An integer step size \(d\ge1\) works whenever
\[
 4r+\delta-p+1\le d\le p-2r+1 .
\]
The upper bound also implies \(d\le p\) and, at every uncaptured stage, that the new post exists and the left/right anchor sets are strictly outside the slab. The estimates are respectively \(p+d+2r\) and \(p+4r+\delta+2-d\), each at most \(2p+1\). In particular **\(p\ge3r+\lceil\delta/2\rceil\)** suffices; one can take \(d=p-2r+1\). The same tradeoff works with a better certified bound on the maximum anchor jump in place of \(2r+1+\delta\). The defective-path bound is an upper bound only, not a claim of sharpness for \(\delta>0\).

## Prior art and verification scope

Compare [Frankl's use of guarded paths](https://www.renyi.hu/~pfrankl/1987-2.pdf), [González Hermosillo de la Maza–Mohar](https://doi.org/10.1016/j.ejc.2023.103809) on isometric guarding, and [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) on speed and hyperbolicity under different metric capture conventions. The proof here uses ordinary endpoint capture and balances two different triangle estimates depending on whether a witness route hits or skips a path slab. The two-cop lower bounds are the cited campaign checkpoints, not attributed to these primary references. [Erde v2](https://arxiv.org/html/2611.36721v2) addresses a weaker universal exponent than Meyniel's square-root conjecture. No priority claim is made. This class theorem was self-audited in Dot, not independently reviewed, formally verified, or submitted to a hosted publication PR.