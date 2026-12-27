# Four-edge cuts in a smallest obstruction

Consider Tutte's 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Suppose it fails and let $G$ minimize first the number $n$ of vertices and then the number of edges over all 4-edge-connected loopless multigraphs without a nowhere-zero 3-flow. Write $m=n/2$.

**Theorem.** The graph $G$ is simple and 5-regular. Every four-edge cut has both shore sizes in $[m-1,m+1]$. There are at most two such cuts. If there are two, then $m$ is odd and there are two disjoint shores $L,R$ of order $m-1$, with no edges between them. The two remaining vertices $s,t$ are adjacent, each having two neighbors in each shore. At each of $L$ and $R$ the possible boundary types are exactly the two types splitting the two edges to $s$.

More precisely, for **every** four-edge cut one of the shores $A$ has a unique boundary type. Every such $A$ consists of a vertex $y$ with two edges to the exterior and three to $X=A-\{y\}$, together with $X$. In every feasible orientation at the five ports of $X$, the minority edge goes to $y$.

Here and throughout we use orientations with zero divergence modulo three, equivalent to nowhere-zero 3-flows. For a shore, take the graph obtained by contracting its exterior, deleting loops. Its incident cut edges are its ports. At four ports the signs occur in two equal pairs, giving three possible types up to global reversal. At five ports there is one minority sign, giving five possible positions. A type or position is feasible when it extends through the shore. Two shores can be joined exactly when they have a common feasible type or position, using the identification of ports across the cut. Reversal on one shore takes care of the overall sign.

## Preliminary reductions

Parallel edges can be eliminated by contracting their endpoints, since two nonzero residues modulo three have all possible sums. More explicitly, orient any extra parallel edges arbitrarily, then choose the two remaining signs for conservation at one endpoint. The contracted equation gives conservation at the other.

For degree four we recall the splitting argument in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/README.md>. Delete the vertex and connect its neighbors in pairs. A pairing fails to preserve 4-edge-connectivity only if a cut of size at most three in the remaining graph separates the pairs, one intact pair on each side. Indeed, with just one port on the smaller port side there are at least three internal cut edges and one new crossing, and with two separated pairs there are at least two internal cut edges and two new crossings. Zero ports on one side needs no new edge.

Two distinct failing pairings would give crossing cuts with one port in each quadrant. Each quadrant has internal cut size at least three. Adding the two cut sizes bounds the sum of the cuts of either two opposite quadrants from above, with excess twice the edge count between the other two quadrants. Thus both cuts have size three, each quadrant has internal cut size three and opposite quadrants are nonadjacent. Consecutive edge counts around the four quadrants then alternate $a,3-a,a,3-a$, making both cuts even, a contradiction. A successful splitting lifts along the two paths of length two.

For degree at least six choose an edge $vu$ at that vertex $v$. Among the subsets of $V(G)-\{v\}$ containing $u$ and having cut size at most five, there is at most one inclusion-maximal set. Indeed, two distinct maximal sets $S,T$ would have union of cut size at least six and intersection of cut size at least four. Submodularity forces equality and $|\delta(S)|=|\delta(T)|=5$. Also
$$
|\delta(S)|+|\delta(T)|=|\delta(S-T)|+|\delta(T-S)|+
2e(S\cap T,V(G)-(S\cup T)).
$$
The last edge count includes $vu$, so both differences have cut size four. This contradicts the odd size of $\delta(S)$ since $S-T$ and $S\cap T$ have even cuts. Pick a second neighbor outside the unique maximal set, or any other neighbor if none exists. Such a choice is possible since there are at least six incident edges. Splitting these two edges drops a cut size only by two and only when both neighbors are on the side away from $v$. All such cuts had size at least six. This contradicts edge minimality by lifting.

These reductions prove simplicity and 5-regularity. In particular $m$ is an integer, four-edge shores have even size, and each has at least two vertices. In fact simplicity gives at least six vertices on each such shore since a subset of size $r$ has cut size at least $r(6-r)$ for $r\le5$.

## Joining copies

Let $U$ have four or five ports, with $|U|<m$. Every nontrivial cut of the induced graph on $U$ has at least two edges. Use the side with at most two ports and count its edges in $G$. Thus joining two copies of $U$ by **any** bijection of ports gives a 4-edge-connected graph. A cut splitting both copies has at least four internal edges, a cut splitting just one copy is controlled by contracting the other, and the remaining cut is the join.

By minimality all these joins have flows. Consequently a four-port $U$ has at least two feasible types, and a five-port $U$ has at least three feasible positions. Otherwise a permutation of the ports could make the two feasible sets disjoint. Permutations of four ports act transitively on the three types.

## The forced vertex

Fix a four-edge cut. Both shores have nonempty feasible sets by contraction and minimality. Since those sets are disjoint, at least one shore $A$ has a unique type $P$. Write $B=V(G)-A$. The copy argument gives $|A|\ge m$. The splitting of the four ports of $A$ into pairs according to $P$ must fail. Otherwise a smaller 4-edge-connected graph has an orientation, and lifting gives opposite signs within the two pairs, which is incompatible with $P$. A loop created by pairing ports with the same endpoint can be discarded and lifted by giving these ports opposite signs.

Hence there is a partition of $A$ into $X,Y$, each incident with the two ports of one pair, and with two or three edges between $X,Y$. This is the descent in the earlier argument. We use minimality of the whole graph to control the other piece of the partition.

* With two joining edges, if both $X$ and $Y$ can split their own exterior pair, the two joining edges also have opposite signs at each side. Reversal permits a join splitting both exterior pairs, a contradiction. So one piece, say $X$, always has equal signs on its exterior pair. Contracting $Y$ preserves this requirement on $X$, forcing type $P$ at $B$, which is impossible. Thus $Y$ is a singleton. This contradicts 5-regularity since $Y$ has four ports.
* With three joining edges, if each piece can place its minority sign on an exterior edge, the three joining edges are uniform on each side. Again reversal would give a join splitting both exterior pairs. So one piece $X$ can have the minority only at the three joining edges. As before, contracting $Y$ preserves the obstruction. Hence $Y=\{y\}$, as claimed.

At the five ports of $B\cup\{y\}$ there can be at most two feasible minority positions. Indeed $B$ lacks type $P$, so its two edges to $y$ have opposite signs, as do its two edges to $X$. The other three edges at $y$ must be uniform. This puts the minority on one of the two edges from $B$ to $X$. The copy argument gives $|B|+1\ge m$, proving the size bound. If $|A|=m$ then $|X|=m-1$, so all three joining positions at $X$ are feasible.

## Two cuts

Crossing four-edge cuts would have all four quadrants of cut size four by the same cut identities. Hence $2m\ge4(m-1)$, impossible. If $m$ is even, all four-edge shores have size $m$ and distinct such cuts would cross. If $m$ is odd, the smaller shores have size $m-1$ and are disjoint for distinct cuts. Three such shores cannot fit.

In the case of two cuts write $L,R$ for the small shores and $\{s,t\}$ for the remaining vertices. Then
$$
8\le|\delta(\{s,t\})|=8-2e(L,R).
$$
Thus $s,t$ are adjacent and $e(L,R)=0$. Take any feasible orientations on $L,R$. Let $a$ be the number of the four edges from $L,R$ entering $s$. Then $4-a$ enter $t$. For $a=0,1,3,4$ one direction of $st$ completes an orientation with indegrees one and four, impossible. Hence $a=2$ always. Reversing either shore independently shows that each sends exactly half its edges to $s$ toward $s$. Each has an even number of edges to $s$, and zero or four would make $st$ a bridge. Both therefore have two edges to $s$ and must split their signs. Since both shores are smaller than $m$, both splitting types occur.

This argument restricts four-edge cuts in a hypothetical smallest obstruction. It does not rule out either the one-cut or the two-cut configuration, or prove existence of a flow when all cuts have size at least five.
