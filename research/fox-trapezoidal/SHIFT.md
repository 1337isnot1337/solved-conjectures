# One graph for the translated layers

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

We work with two checkerboard pieces sharing one face, with any number of marked occurrences. A change of variables turns their entire block determinant into the directed tree polynomial of one graph with four balanced colors. In particular a translated version of the absolute Alexander polynomial is log-concave. We give the precise relation to the original polynomial below. Removing the translation remains open in this argument.

## The two polynomials

Take the block determinant and single-face coupling of the drafts at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex> and <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/06-span-ten/fox-span-ten.tex>, using the tree model of Boninger at <https://arxiv.org/pdf/2608.28484>.

Let $A$ be a connected plane digraph with at least one edge, with incoming and outgoing directions alternating at each vertex. Its faces have two colors, with one face of each color on each edge. Take the marked face to be white. Every face walk can be followed along the arrows. Write $h,w$ for the counts of black and white faces, $m$ for the number of edges, and $p$ for the number of vertices minus one.

On the marked face assign to each edge occurrence a vertex $b(e)$ of a connected balanced digraph $B$ of rank $q$. Take the visits in the order of the arrows along the marked face. Use weights $X,Y$ on $A$ along and against the arrows and $Z,W$ on $B$ in the same convention. The corresponding row Laplacians are grounded once in each graph. Define
```math
 C=\sum_{e=(u,v)\text{ on the marked face}}(e_u-e_v)e_{b(e)}^{\mathsf T},\qquad
 F=\det\begin{pmatrix}L_A(X,Y)&C\\-C^{\mathsf T}&L_B(Z,W)\end{pmatrix}.
```
Here vertex vectors omit the grounded coordinate. Consecutive equal labels telescope to a single difference across a run. This gives exactly the cyclic coupling of the cited face formula, up to a harmless overall sign. Write $F_j$ for the part of bidegree $(p-j,q-j)$ in the two pairs of variables. These parts exhaust $F$, by expansion in the two off-diagonal blocks.

For the link interpretation take the arrow conventions so the centered unsigned Alexander polynomial is $F(z,z^{-1},z^{-1},z)$. This amounts to the ordinary polynomial, normalized to start in degree zero,
```math
 A(t)=\sum_j t^j F_j(t,1,1,t).
```
Indeed setting $t=z^2$ and multiplying by $z^{p+q}$ gives this formula. For an abstract graph we use only the displayed polynomial.

**Theorem.** Define
```math
 \Theta(x,y,Z,W)=\sum_j (xy)^j F_j(x+y,y,Z,W).
```
This is a four-color balanced tree polynomial divided by a monomial. Its coefficients are log-concave without internal zeros along every exchange of two variables with the others fixed. The same log-concavity holds after identifying any two groups of variables within which one allows arbitrary positive constant factors. In particular it holds for
```math
 \Theta(t,1,1,t)=\sum_j t^j F_j(t+1,1,1,t).
```
This last formula changes a single argument in every layer of $A(t)$. The log-concavity assertion does not give log-concavity of $A(t)$ by shifting back, since the final argument remains $t$.

## The auxiliary graph

Keep $B$ and add one vertex for each unmarked white face. Add a new vertex for each edge of $A$, called its slot. Each slot has an assigned vertex. Use $b(e)$ on the marked face and the vertex of its white face otherwise.

* Connect each slot to its assigned vertex by two opposite arcs of weight $x$.
* On the slots around each black face add a directed cycle of weight $y$, going in reverse order to the arrows of that face.
* Keep the two directions of each edge of $B$ with their original weights $Z,W$.

The graph is connected because the face adjacency graph of $A$ is connected, and the slots of the marked face attach to the connected graph $B$. Each of the four colors is balanced. If $\tau$ counts trees toward a chosen root, we claim
```math
 \tau(x,y,Z,W)=x^h(xy)^{w-1}\Theta(x,y,Z,W).
```
The theorem then follows by the mixed-volume formula and Alexandrov–Fenchel argument at <https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md>. The fixed monomial only shifts indices.

## Cycle elimination

Work first at positive variables and set $X=x+y,\ Y=y,\ \eta=xy$. On the $m$ slots let the permutation matrix $P$ send a function to its values on the next slots along the black face arrows. Write
```math
 D=I-P^{\mathsf T},\qquad
 L=X(I-P)+Y(I-P^{\mathsf T}),\qquad M=XI-YP^{\mathsf T}.
```
The matrix $L$ acts on the disjoint union of the black cycles. Let $\bar L$ be its grounding at one slot of each black face, and $\bar D$ the result of omitting the same rows from $D$. Then
```math
 D M^{-1}=\bar D^{\mathsf T}\bar L^{-1}\bar D,\qquad
 \det M=x^h\det\bar L.
```
For the first identity work modulo the constants on each cycle. There $L=(I-P)M$, so $D^{\mathsf T}L^{-1}D=M^{-1}D$ in inverse pairings. The matrices commute and $D$ kills the constants on both sides. Grounding gives the same pairings. For a cycle of length $l$ the two determinants in the second identity are $X^l-Y^l$ and the sum $X^{l-1}+X^{l-2}Y+\cdots+Y^{l-1}$, respectively. The latter follows by deleting each edge in turn. This includes a loop with grounded determinant one.

Use a root of $B$ as ground of the auxiliary graph. Write $R=(R_0,R_B)$ for the matrix that pulls functions on all nonslot vertices back to the slots by assignment, dropping the ground column. Its first block corresponds to the unmarked white faces and the second to $B$. The grounded auxiliary Laplacian is
```math
 \begin{pmatrix}
 M&-xR\\
 -xR^{\mathsf T}&xR^{\mathsf T}R+\mathrm{diag}(0,L_B)
 \end{pmatrix}.
```
Since $M-xI=yD$, eliminating the slots gives
```math
 \tau=x^h\det\bar L\,
 \det\big(\mathrm{diag}(0,L_B)+\eta R^{\mathsf T}\bar D^{\mathsf T}\bar L^{-1}\bar D R\big).
```
Factor $\eta$ from each of the $w-1+q$ rows of the last determinant. Put $J_0=\bar D R_0$ and $J_B=\bar D R_B$. Reversing the Schur complement, what remains after dividing by $x^h\eta^{w-1+q}$ is
```math
 \det\begin{pmatrix}
 \bar L & J_0 & J_B\\
 -J_0^{\mathsf T}&0&0\\
 -J_B^{\mathsf T}&0&L_B/\eta
 \end{pmatrix}.                                                   \tag{1}
```


## Restoring the vertices of the first graph

Let $T$ pull a potential of $A$ back to the slots by using the tail of each edge. Take the potentials grounded at one vertex of $A$. Subtract the value at the chosen ground slot on each black cycle and omit that slot, giving $\bar T$. The incidence formulas give
```math
 \bar T^{\mathsf T}\bar L\bar T=L_A(X,Y),\qquad
 \bar T^{\mathsf T}J_0=0,\qquad \bar T^{\mathsf T}J_B=C.
```
In the first formula, summing the cycle Laplacians over repeated tail labels recovers each edge of $A$ once. In the other two, $T^{\mathsf T}(I-P^{\mathsf T})$ has column $e_u-e_v$ at an edge from $u$ to $v$. Each unmarked white face gives zero by telescoping.

We justify the integral changes of basis so that the identity has the asserted scalar. The map $J_0^{\mathsf T}$ from integer slot coordinates after grounding to integer coordinates of unmarked white faces is onto. Before removing slots, its columns are differences of consecutive white neighbors around each black face, treating the marked white face as ground. They generate the whole lattice by connectivity of the graph on faces. Dropping one column on each black cycle preserves the span because the columns on that cycle sum to zero.

The columns of $\bar T$ are an integer basis of this kernel. In fact the kernel has dimension $m-h-w+1=p$ by Euler’s formula. The slot differences record differences of vertex potentials between the ground tail and all other tails on each black face. These differences determine the potential after grounding, since along each edge the two endpoints occur as successive tails. If the differences are integral the potential is integral as well.

Consequently one can complete $\bar T$ by columns $U$ with $J_0^{\mathsf T}U=I$ to get a unimodular matrix. Apply that change on both sides of the first block in (1). The rows and columns indexed by the unmarked white faces must pair with the new $U$ columns and rows. The two opposite identity blocks give determinant factor one. Thus (1) equals
```math
 \det\begin{pmatrix}L_A(X,Y)&C\\-C^{\mathsf T}&L_B/\eta\end{pmatrix}
 =\sum_j \eta^{-(q-j)} F_j(X,Y,Z,W).
```
Multiplying back proves the tree identity. It holds as a polynomial identity since it holds for all positive variables.
