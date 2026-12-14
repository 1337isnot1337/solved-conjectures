# Unmarked crossing ears on the surviving odd theta

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** This is an exact local obstruction in the [two-mark non-Pfaffian reduction](PORT-FREE-PFAFFIAN-BARRIER.md), not a restriction to some graph order. It supplies conformality for a class of physical reroutings but does not force the rerouting to exist, or a power-of-two cycle. Self-audited; no independent review or priority claim.

In the cubic bipartite suppression $H$, consider the conformal theta remaining after dropping the two marked branch paths of a conformal odd $K_{3,3}$ subdivision. It consists of three internally disjoint odd paths $P_1,P_2,P_3$ from $A$ to $B$, all having the same residue modulo four and containing no mark. It is conformal because each omitted odd branch path can be matched on its internal vertices and the complement of the full subdivision has a matching. An *unmarked matched ear* here is a simple odd path with opposite-color endpoints on the theta, no internal theta vertex and no marked edge, whose internal vertices form whole pairs of a specified matching on the complement of the theta. Use one common complement matching when taking more than one ear.

If the ear endpoints have positions $x,y$ measured in edges from $A$ on **different** arms, then an ear of length $q$ must satisfy
```math
q\equiv x+y\pmod4
```
under the supposition of no port-free conformal four-divisible cycle in the physical residual component. Indeed, close the ear using its two theta prefixes to $A$. This is a simple cycle of length $q+x+y$. The two suffix tails on the incident arms have opposite parities of distance from their deleted endpoints to $B$, since the endpoints have opposite colors and the arms are odd. One tail can be matched without $B$, and the other uses $B$; the third arm's vertices other than $A,B$ can be matched in pairs. The old complement matching covers what remains away from the theta and ear. The cycle is conformal in $H$. It avoids both marked edges, so remains unchanged and conformal when the marked chains are restored using the matching extension in the barrier note. It must be two modulo four, and $2-(x+y)\equiv x+y\pmod4$ for odd $x+y$.

**Cross-ear gate.** Let $x,x'$ be the earlier and later positions in $P_1$, and let $y',y$ be the earlier and later positions in $P_2$. Suppose the two unmarked matched ears are $x$ to $y$ and $x'$ to $y'$, with disjoint interiors and with all four endpoints interior to their respective arms. If the two earlier positions $x,y'$ are odd, then there is a port-free conformal four-divisible cycle.

Under the contrary assumption both ear lengths obey the preceding congruence. Traverse from $A$ to $x$ along $P_1$, take the first ear to $y$, run backwards along $P_2$ to $y'$, take the second ear to $x'$, continue to $B$ in $P_1$, and return to $A$ on $P_3$. It is simple by the prescribed ordering and the disjointness of the theta arms and ear interiors. Its length is congruent to
```math
x+(x+y)+(y-y')+(x'+y')+(|P_1|-x')+|P_3|
=2(x+y)+|P_1|+|P_3|
\equiv0\pmod4.
```
Its complement on the two arms consists of the open segment between $x,x'$ in $P_1$, the open prefix between $A,y'$ in $P_2$, and the open suffix between $y,B$ in $P_2$. Each contains an even number of vertices: $x$ and $y'$ are odd, while $x'$ and $y$ are even by the ear color rule. Match each segment consecutively. The fixed exterior witness matching covers the rest. Thus the displayed cycle is conformal in $H$, and remains unchanged and conformal in the physical graph with the marked chains restored. This contradicts the supposition.

The two omitted marked branch paths in the original conformal $K_{3,3}$ subdivision have exactly this cross order and these endpoint parities. They cannot be used directly because they contain the marks. The result identifies a sufficient targeted replacement: a pair of unmarked matched ears realizing that early-odd cross, even at different positions along the same two arms. The existence of such a replacement is not proved by this local test.
