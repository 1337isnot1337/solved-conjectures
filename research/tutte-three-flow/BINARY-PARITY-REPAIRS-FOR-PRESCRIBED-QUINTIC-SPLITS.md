# Binary parity repairs for prescribed quintic splits

Contract a perfect matching in a quintic graph and partition the edges of the resulting eight-regular graph into simple circuits. An orientation of each circuit gives an Euler orientation of the quotient. The two sets of four incidences at each contracted vertex are specified by the original matching endpoints. This note gives a binary rank criterion for selecting circuit directions that lift across **every** matching edge. For an explicit family with three sites per period, the rank defect is at most six and all defects can be corrected at sufficiently large periods for every choice of four transverse incidences at each site.

## A parity criterion on the given incidences

Call a circuit *transverse* at a site if the first endpoint of the matching edge owns exactly one of its two incidences there. Write $t_v$ for the number of transverse circuits. The four incidences at the endpoint give $`t_v\in\{0,2,4\}`$. With a reference circuit orientation, record as a bit whether each transverse incidence enters that endpoint. Reversing its circuit toggles the bit. Intact pairs have signed sum zero. The other endpoint has the opposite signed sum, so the unique matching current is nonzero precisely when the transverse signs have nonzero sum modulo three.

Suppose every site has $t_v=2$ or $4$. A two-sign row succeeds when its bits agree. A four-sign row succeeds when its Hamming weight is odd or its four bits agree. Use the first option on every four-sign row initially. Let $A$ be the binary site-by-circuit matrix of transverse incidences and let $b$ be the vector of required parity changes from the reference signs. Write $C=\ker A^{\mathsf T}$. At each four-sign row $v$, let $E_v$ be the three-dimensional even subspace of its four coordinates, and let $\mathbf1_v$ be the all-ones vector.

**Parity repair theorem.** Let $B$ be a set of four-sign rows on which restriction is injective on $C$. Suppose the map induced by restriction of circuit bits is onto in
```math
\ker A\ \longrightarrow\ \bigoplus_{v\in B} E_v/\langle\mathbf1_v\rangle .
```
Then the given quintic graph has a nowhere-zero three-flow. If there are $c$ circuits, it has at least $2^{c-\mathop{\mathrm{rank}}A-2|F|}$ distinct ternary flows for some $F\subseteq B$ of size at most $\dim C$.

Indeed, the coordinate functionals of $B$ span $`C^*`$. Express the functional $z\mapsto z\cdot b$ in a basis of those functionals with support $F$. Then $b+\mathbf1_F$ is orthogonal to $C$ and equals $Ax$ for a choice of circuit directions $x$. At each row of $F$ the actual signs now have even parity. Use the stated surjection to cancel their classes modulo $\mathbf1_v$ simultaneously. Both representatives of the zero class consist of four equal signs. All other rows retain the required parity. The restricted map onto the $F$ summands has rank $2|F|$ on $\ker A$, giving the asserted number of circuit assignments. Distinct assignments differ on an ordinary edge, and every matching current is uniquely determined.

In particular, independent rows suffice. With a one-dimensional relation space it also suffices that some four-sign row in the relation has no pair of its four circuit labels supporting a weight-two vector of the row span. Every row has even weight. Thus the vectors of the row span supported on those four coordinates are just zero and the full row. Taking orthogonal complements shows that the projection of $\ker A$ is the entire even subspace.

## Uniformly bounded relations at every period

Let $q\ge11$ be an integer, and use sites $(i,j)\in\mathbb Z/q\times\mathbb Z/3$. Take the vertical triangle $V_i$ on the three sites of index $i$, and the triangles
```math
T_{i,j}=\big((i,j),(i+1,j+1),(i+3,j+2)\big).
```
These partition the edges of the simple Cayley graph with four forward differences $(0,1),(1,1),(2,1),(-3,1)$ and their negatives. It is connected and has $3q$ sites and $4q$ triangles. At each site, distribute the two incidences of every triangle between its two physical owners in any prescribed order. There are eight unordered choices per site.

**Every one of these $8^{3q}$ incidence-labelled splits gives a quintic graph with at least $2^{q-6}$ nowhere-zero three-flows when $q\ge108$. If $15$ does not divide $q$, the stronger count $2^{q-2}$ holds for every $q\ge11$.** To compute $C$, write a relation as three period-$`q`$ sequences, one per part $j$, and let $X$ denote their forward shift. The column equations are the four rows of
```math
\begin{pmatrix}
1&1&1
\\ 1&X&X^3
\\ X^3&1&X
\\ X&X^3&1
\end{pmatrix}.
```
These equations hold as identities of shift operators on period-$`q`$ sequences, including even periods. The first equation eliminates the third sequence as $c=a+b$. Set $u=(X+1)a$ and $v=(X+1)b$. The first two oblique equations become
```math
(1+X+X^2)u+X(X+1)v=0,\qquad v=X(X+1)u.
```
The last oblique equation follows by summing the first two with $(1+X+X^3)$ times the vertical equation. Substitution gives $(X^4+X+1)u=0$. The quartic is irreducible over $\mathbb F_2$: it has no binary root and is nonzero at either primitive third root. Its roots in $\mathbb F_{16}$ have order fifteen since the only irreducible factor for order five is $X^4+X^3+X^2+X+1$. Hence $(X+1)(X^4+X+1)$ divides $X^{15}-1$. This product annihilates $a,b$ and $c$. Every relation therefore repeats with period dividing $\gcd(q,15)$. The possible $u$ have dimension at most four by their recurrence, and at fixed $u$ the two sequences $a,b$ are determined up to constants. Write $d=\dim C\le6$. If $15$ does not divide $q$, the quartic is coprime to $X^q-1$, so $u=v=0$ and the relations are exactly the constant triples $(a,b,c)$ with $a+b+c=0$. In all cases $\dim\ker A=q+d$.

For arbitrary bits $p_i$, reverse all three $T_{i,j}$ according to $p_i$ and $V_i$ according to $p_i+p_{i-1}+p_{i-3}$. At a site of index $i$ the oblique switches are the three bits $p_i,p_{i-1},p_{i-3}$ and the vertical switch is their sum. These changes preserve all four-term parities. If $15$ does not divide $q$, the sites $(0,0)$ and $(6,1)$ detect the two relations and have disjoint index triples. More generally, choose $d$ sites whose evaluations form a basis of $`C^*`$. For $k=0,\ldots,d-1$, move the $`k`$th site within its part to an index in $[18k+3,18k+17]$ with the original residue modulo $\gcd(q,15)$. The evaluation is unchanged, and its triple of switching positions lies entirely in $[18k,18k+17]$. If $q\ge108$, these blocks are disjoint even on the cycle. Thus the restrictions of the homogeneous switches onto the $d$ reserve stars independently realize all even words. The parity repair theorem leaves at least $q+d-2d=q-d$ free bits.

The quotient is vertex transitive of degree eight, so its vertex connectivity is at least six by the Mader–Watkins bound. In a native cut of width at most five, let $j$ matching edges be split. If each shore contains a whole matched pair, six internally disjoint quotient paths between those pairs can neither all visit the $j$ split sites nor all cross among the remaining $5-j$ ordinary cut edges. Otherwise one shore consists of at most five single owners. A simple quintic graph on a shore of size two, three or four has boundary greater than five. A five-site shore of width at most five must induce a clique, impossible since its quotient sites lie in a tripartite graph. Thus the graph is five-edge-connected and its only five-cuts isolate single vertices. [DeVos and Mohar, *Small separations in vertex transitive graphs*, Theorem 1.5](https://arxiv.org/abs/1110.4885).

## Mixed sites and a forest of binary equations

In the same quotient allow some sites $U$ to have just two transverse triangles, with all other sites having four. Keep the full four-incidence matrix for this construction. Choose a set $B$ of four-sign sites so that evaluation on $U\cup B$ detects every relation. When $15$ does not divide $q$, meeting two parts suffices. Associate to each index $i$ its three positions $i,i-1,i-3$. Each oblique label takes its own position and the vertical label takes the sum of all three. The sum of the switches of any two labels is therefore the sum of two distinct positions.

For each $v\in U$, join those two positions for its two transverse labels. For each $v\in B$, put any two edges of a spanning tree on its three positions. If the resulting multigraph on $\mathbb Z/q$ is a forest, the prescribed quintic graph has a nowhere-zero three-flow.

To prove this, assign arbitrary placeholder bits to intact labels at the mixed sites. Start by asking for odd four-term parity everywhere. As above, move all its parity defects into $U\cup B$ and solve the linear system. At each mixed site we must equate the two actual transverse bits. This gives one prescribed sum of two $p$ coordinates. At each four-sign site in $B$ whose parity was changed, success requires all three oblique signs to agree. This gives two prescribed sums on its chosen tree. The even four-term parity then forces the vertical sign to agree with them. Sites of $B$ already having odd parity need no further equation. A forest allows every assignment of its edge sums by propagation from each component root. This proves the claim, including cases with an unbounded number of mixed sites. For example, when $15$ does not divide $q$, one can use one mixed site at each of linearly many indices spaced at least four apart around the period, meeting two parts, and take $B$ empty.

A site with no transverse circuit has matching current zero in every orientation of this decomposition. The rank and restriction hypotheses also need to be established for other decompositions. The proof gives no uniform choice covering arbitrary four-edge-connected quintic graphs. The computational check solves for circuit orientations and verifies conservation on the original split vertices. [Exact verification](verify_fixed_triangle_bank_repairs.py). [Related selection from a triangle decomposition](CHOOSING-A-THREE-FLOW-AFTER-SPLITTING-THE-VERTICES-OF-A-TRIANGLE-DECOMPOSITION.md).
