# Log-concavity in the first coupling layer

OpenAI Codex and Cinna Davis · 27 December 2026

This is a partial result for <https://github.com/1337isnot1337/solved-conjectures/issues/3039>. It gives coefficient inequalities for the four-variable refinement of the Alexander polynomial defined by Boninger, <https://arxiv.org/pdf/2608.28484>. We use Conjectures 1.6 and 1.7 of that paper for the meanings of support and log-concavity.

* For **every** connected alternating diagram, the first coupling layer, when present, has full rectangular support and log-concave coefficients along each row and each column.
* With two connected checkerboard pieces coupled through three distinct marks on each side, all the coefficient inequalities in Conjecture 1.7 hold, including exchanges between the two variable pairs. There is no restriction on the ranks or internal cycles of the pieces.

The first claim concerns an individual layer, and the second concerns a class of diagrams. Neither proves the required shape for the sum of layers in Fox’s conjecture. In particular the coefficient inequalities are along the coordinate exchanges in four variables, while the Alexander polynomial sums coefficients after a specialization.

For full support in every layer see Tomás Correia, *Symmetry and support of Boninger’s polynomial and a sharp sector for Alexander roots*, Section 4, <https://doi.org/10.5281/zenodo.25260751>. That proof contracts an edge and uses root independence. Section 6 proves coefficient inequalities under a reverse twisting hypothesis. We include the support argument for the first layer because it follows from the same graph construction as the row and column inequalities.

## Setup

We take as inputs the block determinant and its face description from the drafts by Instanton31 at <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex> and <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/06-span-ten/fox-span-ten.tex>. The three-mark gluing used below is also from the second draft. We specify the inputs to keep track of which properties the argument needs.

Let $A$ and $B$ be the positive primal graph and the negative dual graph. Each is a union of Eulerian plane digraphs. For $A$ replace each arc by its two directions with weights $X,Y$, one weight per direction, using a consistent convention. Similarly use $Z,W$ on $B$. Let $L_A,L_B$ be the row Laplacians grounded once on each component, of sizes $p,q$. Write $C$ for the grounded coupling matrix. In the variables with the first pair inverted, the refinement has the following form with an auxiliary parameter $u$.
```math
F(u)=\det\begin{pmatrix}L_A&uC\\-uC^{\mathsf T}&L_B\end{pmatrix}
     =\sum_{j\ge0}u^{2j}F_j,\qquad
F(1)=P_K(X^{-1},Y^{-1},Z,W).
```
Each $F_j$ has bidegree $(p-j,q-j)$, so distinct layers do not overlap. Simultaneously switching which member of a variable pair goes along the arrows just renames variables for the inequalities here.

Each nonzero component block of $C$ is, up to sign and grounding, of the form
```math
C_{AB}=\sum_{i=1}^{m}(e_{a_i}-e_{a_{i+1}}) e_{b_i}^{\mathsf T},
\qquad a_{m+1}=a_1 .
```
The $a_i$ are cyclically ordered occurrences along one face of a component on the first side, and the $b_i$ along one face of a component on the other. A vertex can appear several times. The notation $C_{AB}$ in this formula refers only to the given component pair. Transposing gives a formula of the same kind, with a cyclic change of indices.

We use the following consequence of the volume formula in the accompanying winding-level note. If a weakly connected directed graph has arcs partitioned into balanced colors, the polynomial counting outward spanning trees, with one variable for each color, has log-concave coefficients with no internal zeros along every exchange of two variables, the other exponents fixed. This includes nonnegative circulation weights by copying arcs and taking limits. It also holds for inward trees by reversing the arcs. The directed matrix-tree theorem identifies the latter polynomial with a grounded row Laplacian determinant. Balance makes it independent of the root.

## A planar response

Let $L$ be the grounded row Laplacian of one connected Eulerian piece with its two variables, and let $D$ consist of columns $e_{a_i}-e_{a_{i+1}}$ as above. For every monomial in the two variables, its coefficient matrix in
```math
N=D^{\mathsf T}\mathrm{adj}(L)D
```
is a row Laplacian of a nonnegative circulation. In this statement the rows of $D$ use the same ground as $L$, and its columns keep all the marked occurrences.

Indeed $D$ kills the all-ones vector, so both sums vanish for each coefficient matrix. For the off-diagonal entry $i,j$ with $i\ne j$, set $b=a_j$ and $c=a_{j+1}$. The case $b=c$ is zero. Otherwise ground $c$. Changing ground in these pairings has no effect because the full Laplacian has zero row and column sums. For positive real variables its kernel consists of constants and its principal cofactors agree. The ground independence thus holds identically.

We recall the forest calculation for this ground. Write $H=\mathrm{adj}(L)$. For $a$ any vertex, the entry $H_{ab}$, taken to be zero at $a=c$, counts two-component spanning forests oriented toward roots $b,c$ with $a$ in the component of $b$. For example, add an arc $b\to c$ of variable weight $v$. The coefficient of $v$ in the tree sum rooted at $c$ counts all those forests without the condition on $a$ and equals $H_{bb}$. Using $b\to a$ instead gives $H_{bb}-H_{ab}$ and counts the forests with $a$ in the component of $c$. This proves the calculation, including the loop case.

Thus a single forest contributes to $N_{ij}$ by its weight times
```math
{\bf 1}_{a_i\text{ belongs to the }b\text{-component}}
 -{\bf 1}_{a_{i+1}\text{ belongs to the }b\text{-component}} .
```
A positive contribution would put $a_i,b$ in one component and $a_{i+1},c$ in the other, in alternating order on the face. Disjoint connected components cannot realize this. To cover repeated labels, draw a small regular neighborhood of the plane graph. Take the marked occurrences as separate boundary points and connect each to its vertex inside the corresponding vertex disk. The two connections in different components remain disjoint. Alternating boundary points cannot be joined in disjoint pairs on the disk side containing the graph. If consecutive pairs share a marked occurrence, the positive assignment already contradicts that shared label. This proves coefficientwise nonpositivity off the diagonal.

Replacing the occurrence labels by the actual $b_i$ on the opposite side simply identifies some vertices of this circulation. After grounding, it follows that every coefficient matrix in $C_{AB}^{\mathsf T}\mathrm{adj}(L)C_{AB}$ is a grounded circulation Laplacian. This conclusion applies with the two sides exchanged as well.

## The whole first layer

Assume $p,q>0$. Expansion by a Schur complement gives
```math
F_1=\mathrm{tr}\big(\mathrm{adj}(L_B) C^{\mathsf T}\mathrm{adj}(L_A) C\big).
```
In the middle factor $C^{\mathsf T}\mathrm{adj}(L_A) C$ only the diagonal component blocks on the $B$ side affect this trace. Set the other blocks to zero. Each remaining block is a sum of the responses just proved, multiplied by tree polynomials of the uninvolved $A$ components. Their coefficients are nonnegative. Thus after fixing any monomial in $X,Y$, the resulting middle factor is a grounded circulation Laplacian $N$ on $B$. Identify the ground vertices of all $B$ components to make one connected Eulerian graph. This leaves the grounded block matrices unchanged.

The coefficient of the fixed monomial in $F_1$ is then
```math
[s]\det(L_B+sN).
```
This is a three-color tree sum with the exponent of one color fixed. The result is log-concave in $Z,W$ with no internal zeros. If $N\ne0$, both endpoints occur. Indeed take one nonloop arc of the new circulation. In either original direction convention the graph on $B$ is strongly connected, so that arc can be extended to an inward tree using only the chosen original direction, starting with the head of the new arc as root. Root independence allows the same coefficient in the prescribed ground. This also covers $q=1$, when the two endpoints coincide.

Suppose $F_1$ is nonzero. By the same argument with sides exchanged, setting $Z=W=1$ gives a nonzero polynomial having full support in $X,Y$. Therefore no row of $F_1$ is zero. Each row has full support by the preceding paragraph. Interchanging sides gives column log-concavity too. This proves the first assertion. If either rank is zero, the layer is absent.

In particular, when the coupling has rank at most two, there are no missing lattice points in the support of the whole refinement. Indeed the two extreme layers have full rectangular support by the end-layer factorization in the cited block determinant draft. All layers beyond the rank vanish by the same determinant formula. The first layer is present whenever $C$ has positive rank, since at unit weights $F_1$ is a positive scalar times the squared Frobenius norm of $L_A^{-1/2} C L_B^{-1/2}$. These full rectangles give the M-convex support in Boninger’s Conjecture 1.6 in this range, by the exchange argument in that draft.

## Exchanges between the variable pairs for three marks

Assume now a single connected piece on either side, ignoring isolates. Take three distinct marked vertices in each. In the component formula put $m=3$. Write $A_0=\det L_A$ and $A_2$ for the tree polynomial after identifying its three marks. Define $B_0,B_2$ similarly. Then
```math
F(1)=A_0 B_0 + M + A_2 B_2 ,
\qquad M=F_1.
```
There is also an ordinary four-color Eulerian tree polynomial
```math
T=A_0 B_2+M+A_2 B_0 .
```
It comes from gluing the pieces along the three marks after reversing the directions of the second piece and cyclically permuting its labels. The four original colors remain individually balanced.

For clarity, ground the third mark on each side and take the two-by-two Schur complements $S_A,S_B$ on the other marks. Elimination gives the outside factor $A_2 B_2$ and the coupling $D$ shown here.
```math
D=\begin{pmatrix}1&0\\-1&1\end{pmatrix},\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
D\,\mathrm{adj}(S_B)D^{\mathsf T}=(DJ)S_B^{\mathsf T}(DJ)^{\mathsf T}.
```
Indeed $\mathrm{adj}(S_B)=J S_B^{\mathsf T}J^{\mathsf T}$. The columns of $DJ$ are the two grounded differences for the indicated cyclic change of labels. The determinant on the glued graph is $A_2 B_2$ times the determinant of $S_A+(DJ)S_B^{\mathsf T}(DJ)^{\mathsf T}$. Its mixed term is the same as that in the block determinant. The two unmixed terms are $A_0 B_2,A_2 B_0$, whereas the extreme terms in $F(1)$ are $A_0 B_0,A_2 B_2$.

Let $\alpha,\beta$ be two-component exponent vectors of degrees $p-1,q-1$. For a bivariate polynomial $H$, write $H[\gamma]$ for its coefficient at $\gamma$, taking this as zero outside the support. Choose any unit vector $e$ in the first pair and $f$ in the second. Applying the volume inequality to $T$ in the exchange direction $(e,-f)$ gives
```math
M[\alpha,\beta]^2 \ge
A_0[\alpha+e] B_2[\beta-f]\,
A_2[\alpha-e] B_0[\beta+f].
```
Regroup the four scalar factors. This is exactly
```math
M[\alpha,\beta]^2 \ge
\big(A_0[\alpha+e] B_0[\beta+f]\big)
\big(A_2[\alpha-e] B_2[\beta-f]\big).
```
The right side uses the neighbors in direction $(e,f)$ in $F(1)$, hence an exchange direction in $P_K$ because the first pair was inverted. This proves every nontrivial comparison between the two pairs. Within a pair the result follows from the first-layer argument and log-concavity of the four ordinary tree polynomials. This gives the claimed instance of Conjecture 1.7.

The argument uses that the middle layer can be kept fixed while the two end products are interchanged. It gives no such interchange at general coupling rank.

## Direct checks

The accompanying Python checker constructs the dual graph from a rotation system. It enumerates primal spanning trees and counts agreement with the arrows on those trees and their dual complements. It checks the support formula and the row and column comparisons in the first layer on wheels with subdivided rims and parallel spokes, and on grids with several sign patterns. For the wheels with three spokes before taking parallel copies it checks all six exchange directions throughout the support. It uses neither the block determinant nor the gluing identity.
