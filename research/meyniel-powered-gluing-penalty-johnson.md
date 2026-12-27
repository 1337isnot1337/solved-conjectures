# A gluing penalty with centered pieces and a centered isometric interface, at every higher power

Meyniel research, 27 December 2026 UTC. For every integer \(p\ge2\) there are induced connected pieces \(H,B\) glued along a connected common isometric subgraph \(S\), such that each of \(H^p,B^p,S^p\) has a universal vertex, but their union's \(p\)th power needs exactly two cops. Thus a universal vertex in the *powered* interface does not substitute for the [radius-one condition in the base interface](https://github.com/1337isnot1337/solved-conjectures/blob/facfe96dda15c9d8149cb81394c4ac13c6f0aa37/research/meyniel-centered-isometric-interface-sharpness.md). The same \(B,S,p\) has a second isometric host in which the cop number does not increase, although the protected-fold test fails. The result concerns ordinary pursuit on graph powers, not the general Meyniel conjecture.

## Metric and robust isometry of the Johnson graph

Put \(n=p+1\ge3\). Let \(J\) have the \(n\)-element subsets of a fixed \(2n\)-element set as vertices; an edge replaces exactly one element. This is the Johnson graph \(J(2n,n)\). Its distance between \(X,Y\) is \(d=|X\setminus Y|\): a replacement can address only one missing element, and replacing the differing elements one by one attains \(d\). The only vertex at distance \(n\) from \(X\) is its complement. All other vertices are at distance at most \(p=n-1\). Thus \(J^p\) is a complete graph minus the perfect matching of complement pairs.

Deleting any at most three vertices leaves an isometric subgraph. For two surviving vertices at distance zero or one this is immediate. Otherwise cyclically index the two difference sets \(X\setminus Y=(a_0,\ldots,a_{d-1})\) and \(Y\setminus X=(b_0,\ldots,b_{d-1})\). For each ordered pair \((i,j)\) of starting indices use the length-\(d\) geodesic which, at successive steps \(t=0,\ldots,d-1\), removes \(a_{i+t}\) and inserts \(b_{j+t}\) with indices modulo \(d\). At any internal stage, the two partially traversed cyclic intervals have lengths from \(1\) to \(d-1\), and each nonempty proper cyclic interval uniquely specifies its start for a prescribed length. Therefore distinct \((i,j)\) give distinct internal vertices at each stage, and different stages cannot coincide because their distances from \(X\) differ. These \(d^2\ge4\) geodesics are internally disjoint. At most three can meet deletions, so one survives. This proves both isometry and connectedness of all the surviving induced subgraphs used below.

## The two pieces

Choose complementary vertices \(a,b\), and choose \(c\) adjacent to \(a\). Put
\[
 H=J-\{b\},\qquad B=J-\{a,c\},\qquad S=J-\{a,b,c\}.
\]
The exclusive sets are \(\{a,c\}\) and \(\{b\}\), with no crossing edges: \(d_J(a,b)=n\) and \(d_J(c,b)=n-1\ge2\). By the robust isometry proof, \(S\) is isometric in both pieces, and their union is \(J\).

The vertex \(a\) is universal in \(H^p\), \(b\) is universal in \(B^p\), and the complement of \(c\) is universal in \(S^p\). In the last claim the complement of \(c\) lies in \(S\) because \(c\) is distinct from both \(a,b\), and only \(c\) is its power nonneighbor in \(J\). The inclusions and universality all use the retained distances, not ambient shortcuts that disappear on deletion.

In \(J^p\) all closed neighborhoods omit exactly one vertex, and their omitted vertices are distinct. No neighborhood is contained in another; hence it is not cop-win by the dismantling characterization. Two distinct initial cop posts can catch any robber on the first turn, because no vertex is out of range of both posts. This proves the exact penalty. An analogous argument with the [3-sun witness](https://github.com/1337isnot1337/solved-conjectures/blob/facfe96dda15c9d8149cb81394c4ac13c6f0aa37/research/meyniel-centered-isometric-interface-sharpness.md) gives a penalty with cop-win pieces and interface at \(p=1\), but does not assert that they are all centered there.

## Same attachment, different host

Keep \(B,S,p\) fixed and replace \(H\) by \(H_*\), obtained from \(S\) by attaching a private pendant path of length \(p\) at each \(s\in S\). This is precisely the [probe host of the protected-fold theorem](https://github.com/1337isnot1337/solved-conjectures/blob/fd6320ee7a7bb96940d1233256f6234134b9c6f7/research/meyniel-universal-powered-attachment-probe.md). It is an admissible isometric host. Its own power folds away the pendant paths leaf by leaf to \(S^p\). The powered union with \(B\) also folds away just the pendant paths, now to \(B^p\). Indeed a base leaf is dominated in the power by its parent, and deleting it leaves all other base distances unchanged. Both powered graphs are cop-win, so there is no penalty on this host.

Nevertheless the probe union cannot fold onto \(H_*^p\) while deleting **only** exclusive \(B\)-vertices. If it could, the probe theorem would give that same possibility for every isometric host; this would preserve the cop number in the first host, which needs two. Thus unrestricted cop-number equality on the probe host is strictly weaker than the protected-fold test. This comparison holds for the same attachment at every \(p\ge2\).

## Prior art and status

For the standard Johnson graph setting compare [the primary paper on imprimitive distance-transitive graphs](https://projecteuclid.org/journals/michigan-mathematical-journal/volume-58/issue-1/Imprimitive-distance-transitive-graphs-with-primitive-core-of-diameter-at/10.1307/mmj/1242071683.pdf); all distance and disjoint-geodesic facts used here are proved above. The classical [Nowakowski–Winkler criterion](https://www-labs.iro.umontreal.ca/~hahn/IFT3545/nowa_wink83.pdf) gives non-cop-win from lack of a fold. For the distinction from a full resolution, see [Erde v2 on weak Meyniel](https://arxiv.org/html/2611.36721v2). The source check does not establish priority for the gluing example. Self-audited directly in Dot; no independent review, formal verification, or publication PR.
