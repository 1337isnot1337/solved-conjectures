# Meyniel's conjecture: a matched bipartite cover costs at most one cop in every power

2026-12-27 research checkpoint. Self-audited; not independently reviewed. This is an ordinary cop-number transfer for a specific transformation, not a proof of the universal square-root bound. Priority not established.

For a finite connected graph \(G\), form \(M(G)\) on \(V(G)\times\{0,1\}\). Join \((x,0)\) to \((y,1)\) exactly when \(x=y\) or \(xy\in E(G)\). It is the bipartite double cover with an added matching between the two copies of each vertex; it is connected and has \(2|V(G)|\) vertices. For all integers \(p\ge1\),
\[
\boxed{c(G^p)\ \le\ c(M(G)^p)\ \le\ c(G^p)+1.}
\]
Here cops and robber make one endpoint move (or pass) in the indicated power, with capture on equal vertices, not mere base-path intersections. The additive constant is sharp for every exponent.

## Distance and lift audit

For representatives \((x,i)\), \((y,j)\), their distance in \(M(G)\) is the smallest integer at least \(d_G(x,y)\) congruent to \(j-i\) modulo \(2\). The lower bound follows by projection and bipartition parity. For equality, lift a shortest base path; if one more step is needed, use a matching edge at \(y\). Thus any projected move of distance at most \(p\) can be lifted with phase change \(\epsilon=p\bmod2\). The other phase change is available exactly when the distance is at most \(p-1\). Here an unchanged actual vertex is a legal pass, including when the distance is zero.

For the lower bound, play a winning cover strategy internally, project its cop positions in the base power, and lift each actual robber move arbitrarily and legally (one can always use phase change \(\epsilon\)). If capture occurs in the internal game then positions coincide after projection; any earlier projected coincidence already wins the base game. This proves the lower bound and also gives the same direction for finite capture deadlines with equal team size.

## One additional cop is enough

Put \(k=c(G^p)\). Start \(k\) cops above a winning starting configuration in \(G^p\), with one reserve. Lift the \(k\)-cop base strategy until a cop's projected location agrees with the robber's. If this occurs initially or on a robber reply, either it is already capture, or the cop can use its vertical matching edge to capture next turn. So consider a projected agreement right after a cop move. If actual locations differ, that cop is now the **shadow** on the other phase above the robber's base vertex.

Suppose the robber responds with projected distance at most \(p-1\). From the shadow's position either phase of the new base vertex is reachable in one powered move, so the shadow captures. Each response that can avoid that capture must therefore be a base move of distance exactly \(p\), with phase change \(\epsilon\). The shadow can use the same phase change to follow to the new base vertex on the opposite phase, renewing the invariant. This reasoning also covers any robber pass (and for even \(p\), the forced phase change is zero).

While the shadow handles the robber, the remaining \(k\) cops return to the winning base starting configuration. This takes at most \(D=\operatorname{diam}(G^p)\) turns in projection. On a further cop turn, each can stay or use a vertical matching edge to finish on the current robber's phase. If the robber survives its reply, it changes phase by \(\epsilon\). At the next cop turn every active cop is therefore at phase \(s+\epsilon\) where \(s\) is the robber's current phase. By always lifting the chosen base strategy with phase change \(\epsilon\), all active cops finish on the current robber phase after each move. Every projected capture immediately after a cop move is an actual capture. If a robber reply voluntarily runs onto a cop in projection with the opposite phase, a matching edge captures at the next cop move. Thus the other \(k\) cops execute a winning base strategy while the shadow keeps the phase clock fixed.

If \(k\) cops have a base strategy guaranteeing capture by the end of the \(T\)-th cop turn (\(T\ge1\)), the same argument gives a cover guarantee with \(k+1\) cops by turn \(2T+D+1\). Initial placement and captures on robber replies are counted as already won before the next cop move. A projected capture on such a reply takes at most that next cop turn to realize, which lies within the corresponding \(T\)-turn stage unless it follows the \(T\)-th cop move; in that case the stated base guarantee would already have forced capture before the reply.

## Sharpness for every \(p\)

For \(p\ge2\), let \(G=C_{2p}\). The base power \(G^p\) is complete. In \(M(G)^p\), vertices at base distance less than \(p\) are adjacent in either phase (apart from equality); an antipodal pair at distance \(p\) is adjacent in the phase combination with change \(\epsilon\) and nonadjacent in the other one. Thus the cover power is a complete graph with a perfect matching removed. The robber can evade one cop indefinitely by starting at the cop's unique nonneighbor and moving to the new unique nonneighbor after every cop move. If the cop passes, so can the robber; otherwise the old and new nonneighbors are distinct adjacent vertices, since they would be a deleted pair only if the cop had moved to its own nonneighbor, which is illegal. Two cops at distinct vertices dominate the graph immediately. Hence \(c(M(G)^p)=2=c(G^p)+1\). For \(p=1\) use \(G=K_2\), whose matched cover is \(C_4\), again the complete graph on four vertices minus a matching.

The same transfer reduces the square-root cop-number question for any fixed graph power to powers of bipartite bases at a factor two in the base order. At \(p=1\) the bipartite reduction is already known. Neither that reduction nor the new additive estimate proves the required bound on the bipartite class.

## Prior art and exact scope

[Bonato–Cushman–Marbach, Theorem 4.5](https://cdm.ucalgary.ca/article/download/77299/58834#page=16) gives \(c(G)\le c(G\times K_2)\le2c(G)\) in its connected, nonbipartite-base setting for the **ordinary** (unmatched) cover. Their lower-bound projection/lifting argument and bipartite reduction precede this work. The matched construction changes the graph by adding every vertical copy edge; it does not improve the theorem for ordinary Kronecker covers. Targeted searches for matched covers and additive cop-number transfer did not establish priority. [Erde v2](https://arxiv.org/html/2611.36721v2) treats the weak universal power-saving conjecture, not the original square-root assertion. Nothing here assumes cop number is monotone under adding edges.
