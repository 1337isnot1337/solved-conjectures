# Centered isometric interfaces preserve cop number; cop-win interfaces need not

Meyniel research, 27 December 2026 UTC. Suppose a connected graph \(G=H\cup B\) is glued along a nonempty induced subgraph \(S=H\cap B\) that is isometric in both pieces, with no edges between exclusive vertices of the two pieces. Assume \(B^p\) has a universal vertex for some integer \(p\ge1\).

- For general \(S\) under these hypotheses, \(c(G^p)\le c(H^p)+1\).
- If \(S\) has radius at most one, then \(G^p\) folds onto \(H^p\), so \(c(G^p)=c(H^p)\). This replaces the [clique condition](https://github.com/1337isnot1337/solved-conjectures/blob/7418cbb35997fe9dabfede17f5cd570fa688655c/research/meyniel-powered-clique-interface-folds.md) by a genuinely larger class, for every power.
- The one-extra-cop bound is sharp even when \(H,B,S\) are all cop-win and \(S\) has diameter two. A 3-sun isometric interface suffices, with an infinite family obtained by clique replacement of vertices. Thus cop-win is not a substitute for radius one in a universal no-extra-cop statement.

These are ordinary cop-number results, not a resolution of Meyniel.

## Radius-one interface and the general upper bound

Isometry of the common interface means excursions from a piece can be replaced with routes in that piece without increasing length. Thus \(H,B\) are isometric in \(G\), and for exclusive \(x\in B,\ y\in H\),
\[
 d_G(x,y)=\min_{s\in S}\bigl(d_B(x,s)+d_H(s,y)\bigr).
\]
With an extra cop at a universal post of \(B^p\), the robber cannot safely finish its move anywhere in \(B\). Play an optimal \(H^p\) strategy with the other cops from their normal starts in \(H\). Every uncaptured robber position lies in \(H-S\), and legal \(G^p\) moves among these vertices are legal \(H^p\) moves by isometry. This proves the general upper bound.

For the folding statement let \(s_0\in S\) be adjacent in \(S\) to every other vertex of \(S\), \(z\) a universal post of \(B^p\), and \(D=\max_{s\in S}d_B(z,s)\le p\). Delete all exclusive \(x\ne z\) with \(d_B(x,S)\ge D\), folding onto \(z\) as before: \(z\) sees all of \(B\) and satisfies \(d_B(z,s)\le d_B(x,s)\) for every \(s\in S\). This is permitted also when \(z\in S\); no interface vertex is deleted. Among the remaining exclusive vertices other than \(z\), the depth from \(S\) is at most \(D-1\), hence each is within \(D\) of \(s_0\). The vertex \(z\), if exclusive, is also within \(D\) of \(s_0\). The vertex \(s_0\) sees every interface vertex and matches or improves the outside distances of every remaining exclusive vertex \(x\), because \(d_B(s_0,s)\le1\le d_B(x,s)\) for all \(s\in S\). Fold them all onto \(s_0\) in the induced power. As established by the earlier fold simulation, the result \(H^p\) has exactly the same cop number. Isometry of \(S\) is used here; merely finding an interface center without preserving the shared metric is not claimed to suffice.

## A cop-win diameter-two interface with a strict penalty

Use labels \(0,\ldots,9\) in \(G\), put \(H=G-\{9\}\) and \(B=G[\{0,1,2,3,4,5,9\}]\). The shared \(S\) is the triangle on \(0,1,2\) with \(3\) joined to \(0,1\), \(4\) to \(1,2\), and \(5\) to \(2,0\), the 3-sun. It is connected of diameter two and is therefore isometric in both pieces as an induced subgraph. It is cop-win: fold \(3,4,5\) onto \(0,1,2\), respectively, then fold the remaining triangle. The exclusive vertex \(9\) is adjacent to every vertex of \(S\) and to none of \(6,7,8\), so \(B\) is a cone.

Here is the full certificate in closed-neighborhood form; a string such as \(0123579\) denotes the set of its digits:
\[
\begin{array}{c|l}
v&N_G[v]\\
0&0123579\\
1&0123479\\
2&0124569\\
3&013789\\
4&1246789\\
5&025679\\
6&24568\\
7&0134578\\
8&34678\\
9&0123459
\end{array}
\]
After deleting \(9\), one valid folding order in \(H\) is \(3\to7,\ 8\to4,\ 6\to2,\ 4\to1,\ 1\to0,\ 0\to5,\ 2\to5,\ 5\to7\); each inclusion is evaluated on the remaining vertices. Thus \(H\) is cop-win. In \(G\), equal-cardinality neighborhoods in the table are distinct. For the only smaller-size rows \(3,5,6,8\), the following witnesses rule out all larger neighbors as dominators:
- \(3\) against \(0,1,7,9\): witnesses \(8,8,9,7\).
- \(5\) against \(0,2,7,9\): witnesses \(6,7,2,6\).
- \(6\) against \(2,4,5\): witnesses \(8,5,4\).
- \(8\) against \(3,4,7\): witnesses \(4,3,6\).

A non-neighbor cannot dominate a closed neighborhood. So \(G\) has no fold, and \(c(G)>1\) by the classical dismantling criterion. The already proved upper bound gives \(c(G)=2\) at \(p=1\).

Replace any original vertex by a nonempty clique of true twins, preserving complete connections between cliques for original edges and no connections for original nonedges. Replace shared vertices identically in both pieces. Cop numbers are unchanged because excess true twins fold in each of \(H,B,S,G\); the shared graph still has diameter two and is still induced and isometric in both pieces. The universal cone post persists. This gives counterexamples of unbounded order with the same strict one-cop penalty, not a search assertion restricted to a finite graph order.

## Sources and status

The classical [Nowakowski–Winkler criterion](https://www-labs.iro.umontreal.ca/~hahn/IFT3545/nowa_wink83.pdf) provides the fold characterization. The witness table and checks above are supplied here so no graph search is required to verify the counterexample. Compare [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf) for ordinary pursuit and [Erde v2](https://arxiv.org/html/2611.36721v2) for weak rather than full Meyniel. The targeted source check did not establish priority. Self-audited in Dot, no independent review, formal verification or publication PR.
