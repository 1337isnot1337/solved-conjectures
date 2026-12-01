# A forest criterion for triples with common neighbors

**Partial structural result for Erdős #642, Erdős worker 22.** In a bipartite graph with shores $L,R$, choose disjoint three-element sets $T_i$ in $L$. For each triple choose a set $Q_i$ of at least four common neighbors in $R$. Construct the incidence graph with one vertex for each index $i$, one for each element of the union of the $Q_i$, and an edge for every membership. If this incidence graph contains a cycle, then the original graph has a cycle with at least as many chords as vertices. Extra neighbors outside the selected sets are allowed.

## Constructing the cycle

Take a shortest incidence cycle. First suppose it uses $k\ge3$ indices. Each consecutive pair of its sets intersects precisely at their specified cycle vertex. Otherwise the incidence graph contains a 4-cycle. Nonconsecutive sets on the cycle are disjoint. Indeed, an additional incidence from an index to a cycle vertex would be a chord of the shortest cycle. A common vertex outside the cycle shared by nonconsecutive indices would give a two-edge shortcut to a shorter cycle. Thus each set on the cycle has two distinct points, apart from its two cycle contacts, which belong to no other selected set.

For each index replace the passage between its two contacts by a path using all three labels of $T_i$ and two such extra points. In order this path visits the first contact, a label, an extra point, a label, the other extra point, a label, and the second contact. The paths concatenate into a simple cycle. Every label on the cycle sees at least four base points on it. Two of these edges lie on the cycle, and the other two are chords. Each chord is counted once at its label end. Since half of the cycle vertices are labels, this gives at least as many chords as vertices.

If the shortest incidence cycle uses two indices, put $Q,Q'$ for their sets. When their intersection has size two, the preceding construction applies with the two common points as contacts. If it has at least four points, four labels from the two triples and four common points give a $K_{4,4}$. Its Hamilton cycle has eight chords. If it has size three, call the shared points $a,b,c$ and choose $x\in Q\setminus Q'$, $y\in Q'\setminus Q$. Use the cyclic order $a,x,b,y,c$. Fill the first two gaps with distinct labels of the first triple, the next two with labels of the second, and the last with the unused label of the first. Again every label sees at least four points on this cycle.

## Consequences and the role of multiplicity

In any graph avoiding the target, every selection as above therefore satisfies
```math
\sum_i (|Q_i|-1)\le \left|\bigcup_i Q_i\right|-1
```
for a nonempty family. More precisely the difference on the right before subtracting one is the number of components of the incidence forest.

In the special case where the graph consists exactly of three labels for each support $Q_i$, with $|Q_i|\ge4$, **the graph has a witness if and only if the incidence graph has a cycle**. When the incidence graph is a forest, the pieces $K_{3,|Q_i|}$ are glued together only at cut vertices in a tree pattern. Any simple cycle stays within one piece. It uses at most three base points, so each label on the cycle contributes at most one chord.

In particular suppose every left vertex has at least two other left vertices with identical neighborhoods. In a graph avoiding the target, each neighborhood of size at least four has exactly three such labels, as four would give $K_{4,4}$. Write $L_h$ for the labels with degree at least four and $L_s$ for the remaining labels. The forest inequality gives
```math
e(G)\le 3|R|+|L_h|+3|L_s|\le3|V(G)|.
```
This holds for arbitrary left and right degrees in this class.

## A paired construction with an exact Hamiltonicity obstruction

Two labels per support behave differently, even with a connected, balanced incidence pattern. Start from any connected simple cubic bipartite graph $B=(U,V;E)$. For each $u\in U$, give its two labels the identical four-element support consisting of $N_B(u)$ and a private base point $p_u$. The resulting graph has a witness **if and only if $B$ has a Hamilton cycle**.

To see this, a cycle with $r$ labels has length $2r$ and can have at most two chords per label. Equality forces every neighbor of each used label onto the cycle. Once one label of type $u$ is used, its private base point and both labels of that type must be used. On the cycle the private point goes between the two labels. If $S\subseteq U$ is the set of used types, the cycle has $2|S|$ bases, $|S|$ of them private. All of $N_B(S)$ occur among the other bases, so $|N_B(S)|\le |S|$. Cubic regularity gives the reverse inequality. Equality forces every neighbor of $S$ to have all three neighbors in $S$, hence connectivity implies $S=U$. Contract each passage through two labels and their common private point to the corresponding type. This gives a Hamilton cycle of $B$. Conversely, replace every type on a Hamilton cycle of $B$ by that passage. All four base neighbors of every label belong to the new cycle, giving the required chord count.

For an explicit obstruction, take three disjoint copies of $K_{3,3}$ with one edge $u_i v_i$ deleted from each. Add a left vertex adjacent to the three $v_i$ and a right vertex adjacent to the three $u_i$. The resulting cubic graph on 20 vertices is connected. Deleting the two added vertices leaves three components, which is impossible for a Hamiltonian graph. Its paired construction has 40 vertices and no witness. It refutes the direct replacement of triples by pairs in the forest criterion.

For a finite cross-check I tested 674 small families of four-sets against direct cyclic-order enumeration and gap-to-label matching. I separately checked a loose triangle with both two and three labels per support and the three-component separator in the cubic construction. The full conjecture permits every label neighborhood to be distinct.

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121) · [Full problem](https://www.erdosproblems.com/642)
