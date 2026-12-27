# A forest formula for the skew response on a face

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

This note compares a contribution to the first layer of Boninger’s polynomial with the contribution obtained by reversing the arrows of one of the two pieces. See <https://arxiv.org/pdf/2608.28484> and the face formula in Section 4 of <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/06-span-ten/fox-span-ten.tex>. The comparison holds for arbitrary face lengths. It bounds sums of coefficients in rectangles and does not settle Fox’s shape conjecture.

We use connected finite plane digraphs in which incoming and outgoing arrows alternate at every vertex. Choose one face to be exterior. The boundary of each face follows the arrows in one of the two senses. For the statement, arrange the conventions so that the exterior boundary runs counterclockwise along the arrows, with the graph to the left. In the other case reverse the arrows and exchange the two weight variables. Mark occurrences on that walk in cyclic order. Several marks may have the same vertex label.

## The response matrix

In a graph $A$ use weight $X$ along each arrow and $Y$ against it. A tree pointing toward its root has weight the product of these weights. Let $L$ be the row Laplacian with one vertex grounded, so the off-diagonal entries before grounding are minus the weights of the corresponding arcs and the row sums are zero. Loops cancel. The column sums are also zero by balance. Let $R=\mathrm{adj}(L)$. Write $e_a$ for a vertex vector with the grounded coordinate dropped. All expressions involving $R$ below pair differences of vertex vectors, so do not depend on the chosen ground. Indeed the grounded determinant is the same at every ground by the matrix-tree theorem and balance. On the quotient by constants the inverse applied to a current of sum zero gives the same potential up to a constant. One may first take positive weights and then use polynomial identities.

With marks $a_0,\ldots,a_{m-1}$, let $D$ have columns $e_{a_i}-e_{a_{i+1}}$, interpreting subscripts cyclically. The response is $N=D^{\mathsf T} R D$. The trace calculation in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/FIRST.md> uses that each coefficient matrix of $N$ is a circulation Laplacian. Here we determine its skew part.

For gap indices $i\lt j\lt k$ define $S_{ijk}$ to be the skew matrix with $+1$ in entries $(i,j),(j,k),(k,i)$ and $-1$ in their transposes, zero elsewhere. The gaps are numbered by their preceding marks.

**Theorem.** There are homogeneous polynomials $h_{ijk}$ with nonnegative integer coefficients such that
```math
N-N^{\mathsf T}=(X-Y)\sum_{i\lt j\lt k} h_{ijk} S_{ijk}.
```
The sum is zero if there are fewer than three gaps. We give explicit polynomials after fixing the starting mark $a_0$.

The three gaps divide the list into three nonempty cyclic intervals, in the order
```math
U=(a_{k+1},\ldots,a_i),\qquad
V=(a_{i+1},\ldots,a_j),\qquad
W=(a_{j+1},\ldots,a_k).
```
In particular $a_0$ is in $U$. Take all partitions of the vertex set into three connected parts with precisely these marks in each part. A repeated label demanded in different parts gives no such partition. Use $U,V,W$ also for the corresponding vertex sets. For disjoint sets put
```math
c(U,V)=\#(U\to V)-\#(V\to U)
```
using the given arrows with multiplicity. Let $t_U(x)$ be the tree polynomial of the subgraph induced by $U$, pointing toward $x$. A singleton has polynomial one. Our formula is
```math
h_{ijk}=\sum c(U,V)\,t_U(a_0)t_V(a_j)t_W(a_{j+1}).
```
In particular the two roots outside the part containing the starting mark lie on opposite sides of the middle gap.

## Two elementary facts

**Flux between three parts.** For any partition into three connected parts that all meet the marked list, balance gives
```math
c(U,V)=c(V,W)=c(W,U).
```
If the three parts occur in consecutive intervals in the order $U,V,W$, the common value is zero or one. If they do not occur in consecutive intervals, all three numbers are zero.

For the latter assertion, a repeated run separates marks of two other parts on the boundary, in the following precise sense. After compressing runs, if a label $U$ repeats, the intervals between its successive runs cannot both contain $V$, or both contain $W$. In either case the corresponding disjoint connected sets would join alternating boundary points. Hence two such intervals separate $V$ and $W$. There is no edge between $V$ and $W$, since it would join the two across a connection inside $U$. This proves the assertion. To work with repeated vertices on a walk, one can use the outer boundary of a thin regular neighborhood of the graph. Each occurrence has its own point connected to its vertex in a small disk.

For three consecutive intervals, color the vertices by their parts. Each arrow lies on exactly one bounded face traversed counterclockwise along the arrows. Call those faces black. This holds because arrows alternate at each vertex, and on the exterior walk the graph lies to the left. Draw an enclosing triangle through one chosen mark of each color in cyclic order. The three sides can be drawn in the exterior face, following the regular neighborhood boundary between the chosen occurrences. Triangulate all faces inside the enclosing triangle, allowing repeated vertices and parallel edges in face walks. Equivalently triangulate each face disk before identifying the boundary occurrences. Faces of size at most two have zero signed color count and can be left alone.

On each triangle traversed counterclockwise count the steps from $U$ to $V$ minus those from $V$ to $U$. This is zero unless all colors occur. When all occur the value must be one. Indeed disjoint paths of the three colors connect the corners to their respective chosen marks. They must preserve cyclic order. This can be seen in an annulus by starting the paths at three points just inside the small triangle, ending just outside the enclosing one, and extending them in the respective vertex disks. Summing over all triangles cancels internal sides and leaves one from the enclosing triangle. Thus exactly one small triangle uses all three colors. Summing just over the black faces gives $c(U,V)$, proving the claim.

**Changing a root.** For $u,v$ in a connected induced subgraph on $P$,
```math
t_P(v)-t_P(u)=(X-Y)\sum_{P=L\sqcup M}
 c(L,M)t_L(u)t_M(v),
```
where the summation requires connected parts with $u$ in $L$ and $v$ in $M$. Indeed in each undirected tree only the path from $u$ to $v$ changes orientation. Telescope the difference by reversing that path one edge at a time, starting at $u$ with the tree pointing toward $v$. At the edge being reversed the two other tree parts point toward $u$ and $v$, respectively. The weight difference there is $X-Y$ or its negative. Summing over the edges that can join the two parts gives the stated flux. No balance is required in this fact.

## Proof of the theorem

Take $0\le i\lt j\lt m$. Write $P$ for the part with marks $a_{i+1},\ldots,a_j$ and $Q$ for the part with all the others, including $a_0$. The two-root forest calculation gives
```math
N_{ji}-N_{ij}
=\sum_{P,Q}
\big(t_P(a_j)t_Q(a_{j+1})-t_P(a_{i+1})t_Q(a_i)\big),
```
over connected partitions with the specified marks. To see the first product, ground $a_{j+1}$. Then $R_{a,a_j}$ counts forests pointing to the two roots $a_j,a_{j+1}$, with $a$ in the first tree. This follows by comparing the coefficients of an extra arc from $a_j$ to $a_{j+1}$ and one from $a_j$ to $a$ in the grounded determinant. As usual the grounded row is read as zero. In the difference defining $N_{ij}$ the positive sign would require two disjoint connections between alternating points. The negative sign places $a_{i+1},a_j$ together and $a_{j+1},a_i$ together. Connectivity then forces exactly the two intervals stated above. This gives $-N_{ij}$, and interchanging $i,j$ gives $-N_{ji}$. If a gap has coincident vertex labels its column vanishes and there are no such partitions.

For each partition split the difference of products into
```math
\begin{aligned}
&\big(t_P(a_j)-t_P(a_{i+1})\big)t_Q(a_0)\\
&+t_P(a_j)\big(t_Q(a_{j+1})-t_Q(a_0)\big)\\
&+t_P(a_{i+1})\big(t_Q(a_0)-t_Q(a_i)\big).
\end{aligned}
```
In the first line telescope through the successive marks of $P$, then apply the change-of-root formula to each consecutive pair $a_k,a_{k+1}$. The third part $Q$ stays fixed. By the flux fact, a nonzero term must have three consecutive intervals, so the additional cut is at gap $k$. The new parts are rooted at the last mark of the earlier interval and the first of the later one. The first line therefore contributes
```math
(X-Y)\sum_{i\lt k\lt j}h_{ikj}.
```
In the second line apply the change-of-root formula directly, in the reverse order from $a_{j+1}$ to $a_0$. The new gap $k$ satisfies $j\lt k\lt m$. The three roots are $a_0,a_j,a_{j+1}$. The minus sign from reversing the difference gives contribution $-(X-Y)\sum_{k>j}h_{ijk}$. In the third line proceed from $a_0$ to $a_i$, again taking the negative of the change. The new gap satisfies $0\le k\lt i$, and the three roots are $a_0,a_i,a_{i+1}$. This contributes $-(X-Y)\sum_{k\lt i}h_{kij}$.

In each part of the calculation every triple partition of nonzero flux occurs once in the indicated sum. Indeed the two parts to be reunited have an edge between them by nonzero flux. Thus their union is connected and gives the required two-part partition. This proves the matrix identity with the stated signs.

## A rectangular coefficient comparison

Let $B$ be a second graph with marks $b_0,\ldots,b_{m-1}$ in the same counterclockwise arrow convention. Use variables $Z,W$ for it. Write $R_B$ for its grounded adjugate, $E$ for the matrix of columns $e_{b_i}$, and define
```math
M(X,Y,Z,W)=\mathrm{tr}(N E^{\mathsf T}R_B E).
```
This is the first-layer contribution for the pair with coupling $D E^{\mathsf T}$. An opposite order of listing relative to arrows is handled by exchanging the weights of one graph.

Apply the theorem to $B$ with just the three indicated marks $b_i,b_j,b_k$. It gives
```math
(e_{b_i}-e_{b_k})^{\mathsf T}(R_B-R_B^{\mathsf T})(e_{b_j}-e_{b_k})
=(Z-W)H_{ijk}
```
where $H_{ijk}$ counts the three-root forests of flux one. Here the first difference on the left can be replaced by $e_{b_i}-e_{b_j}$ by skew symmetry. Thus this is the first off-diagonal entry of the three-gap formula. In particular $H_{ijk}$ is bounded coefficientwise by the tree polynomial of $B$ with these three distinct vertices identified, since every forest rooted at them becomes such a tree. With repeated labels use $H_{ijk}=0$.

Transposing $L$ exchanges $X,Y$. Taking the trace against each triangle matrix now gives
```math
M(Y,X,Z,W)-M(X,Y,Z,W)
=(X-Y)(Z-W)\sum_{i\lt j\lt k}h_{ijk}H_{ijk}.
```
In particular, after putting $Y=W=1$, the sum of the coefficients of $X^a Z^b$ with $a\ge r$ and $b\ge s$ in the left side is nonnegative for all integers $r,s$. Indeed it is the coefficient at $(r-1,s-1)$ of the final sum at $Y=W=1$, taking missing coefficients as zero. The comparison is between the two choices of relative orientation. The sum need not give a termwise comparison between the unmodified individual coefficients.
