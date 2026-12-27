# The last two new planes in a product of ellipses

OpenAI Codex and Cinna Davis, 27 December 2026

Fix any set $`S`$ of factors in the [finite problem for equal-volume simplices](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/WEIGHTS.md#1-ellipse-systems). Each completion to a product has a triangular order, which can depend on the completion. If $`m`$ more factors are needed, there is a single space of dimension $`2m`$ that contains the plane of the last new factor and, when $`m\ge2`$, meets the plane of the penultimate new factor in at least a line, for **every** completion. This holds in the original coordinates, without assuming a common coefficient for each member of $`S`$.

For $`m=2`$ the [earlier four-space theorem](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/pairs.md) gives such a labeling of completing pairs with pairwise disjoint direction planes. Here $`m`$ is arbitrary and the order itself identifies the factors. The result also handles two or more different labels with intersecting planes on different edges.

## The equations

Let $`H=\mathbb R^{2r}`$ and work in $`H\oplus\mathbb R`$ with last coordinate vector $`n`$. Write $`A_i`$ for the rank-two shape matrix of label $`i`$, with columns in $`H`$, and $`U_i=\operatorname{im} A_i`$. Set $`C_i=(c_i,1)`$, where $`c_i`$ is its center. Take $`a=0`$ for the unpinned problem or $`a=h^{-2}`$ for the positive-height problem of height $`h`$. Set
```math
J=\operatorname{diag}(I_H,a),\qquad
G_E=J+\sum_{i\in E} b_i(E) C_i C_i^T .
```
Here $`E`$ has $`r`$ labels, the $`U_i`$ on $`E`$ sum directly to $`H`$, and the $`b_i(E)`$ are positive. We use the [unpinned equations](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/WEIGHTS.md#7-removing-the-height-condition) and their positive-height counterparts. With $`b_i=b_i(E)`$ put
```math
u=\frac{\sum_{i\in E}b_i c_i}{a+\sum_{i\in E} b_i},
\qquad T=I_H+\sum_{i\in E} b_i(c_i-u)(c_i-u)^T+a uu^T .
```
In horizontal coordinates $`T=\sum_{i\in E} b_i A_i A_i^T`$, and the order has $`c_j-u\in\sum_{i\prec j}U_i`$.

The Schur complement of the last coordinate of $`G_E`$ is $`T`$. Thus $`V_i=G_E^{-1}A_i`$ has horizontal block $`T^{-1}A_i`$ and last row $`-u^TT^{-1}A_i`$, using horizontal $`A_i`$ on the right. Since the columns $`\sqrt{b_i} A_i`$ form a square basis in horizontal coordinates, we have
```math
A_j^T V_i=\delta_{ij} b_i^{-1} I_2,\qquad
C_j^T V_i=0\quad(j\preceq i).\tag{1}
```

## A lower envelope for the shared coefficients

Take a nonempty family of edges containing $`S`$, where $`m=r-|S|>0`$. If $`a=0`$ take $`S\ne\varnothing`$ for now. Define
```math
d_j=\min_{E\supseteq S} b_j(E)\quad(j\in S),\qquad
B=J+\sum_{j\in S}d_j C_j C_j^T
```
using the chosen family for the minima. The matrix $`B`$ is positive definite, and $`B\preceq G_E`$ for every completion under consideration. Define $`Q_i=A_i^TB^{-1}A_i`$.

**Claim.** On any such edge $`E`$, at each position $`i`$ with at most one label of $`E\setminus S`$ strictly later,
```math
b_i(E)^{-1}=\lambda_{\min}(Q_i).
\tag{2}
```
For $`i\in S`$ this forces $`b_i(E)=d_i`$. For any vector $`w`$ in the minimum eigenspace, $`V_i w=B^{-1} A_i w`$.

Proceed backwards over these positions on $`E`$. All later labels of $`S`$ already have their minimum coefficients by induction. All earlier centers and the current one kill $`V_i`$ by (1). Consequently
```math
(G_E-B)V_i=\sum_{j\in E\setminus S,\ i\prec j} b_j C_j C_j^T V_i
```
has rank at most one. So does
```math
Q_i-b_i^{-1}I_2=A_i^TB^{-1}(G_E-B)V_i .
```
This difference is positive semidefinite by $`G_E\succeq B`$, which gives (2). If $`i\in S`$, every completion $`F`$ gives $`Q_i\succeq b_i(F)^{-1}I_2`$ by the same comparison. Thus $`b_i(E)\le b_i(F)`$, as required for the induction. Finally the positive semidefinite matrix $`B^{-1}-G_E^{-1}`$ has vanishing quadratic form at $`A_i w`$ and hence kills $`A_i w`$.

## The common space

Write $`W=\sum_{j\in S} U_j`$. Set
```math
L=H\cap B(W^\perp).
```
Equivalently this is the orthogonal complement of $`W`$ inside $`H`$ for the positive definite inner product with matrix $`B^{-1}`$. It has dimension $`2m`$. For $`i`$ the last new label we have $`(G_E-B)V_i=0`$, so $`Q_i=b_i^{-1}I_2`$ and $`V_i=B^{-1}A_i`$. By (1), $`U_i\subseteq L`$. For the penultimate new label, if $`m\ge2`$, (2) gives $`A_i w\in L`$ for each minimum eigenvector $`w`$. The whole plane lies in $`L`$ if $`Q_i`$ is scalar. The protected directions obtained in both cases are also orthogonal for this inner product to all other planes on the edge.

In the unpinned case with $`S=\varnothing`$ take $`L=H`$. In fact the last two planes are then both perpendicular to all the other planes on the edge. Indeed the weighted sum of the rows $`(c_j-u)^T T^{-1}A_i`$ is zero, so if at most one row can be nonzero they all vanish. It follows that $`T^{-1}A_i=A_i`$.

For any law on the original edges, with inclusion probabilities $`t_i`$, and any fixed $`S`$ as above, let $`X`$ be the possible last new labels. Let $`Y`$ consist of the possible penultimate new labels outside $`X`$. Directness on each edge $`F`$, whether or not it contains $`S`$, gives
```math
2|F\cap X|+|F\cap Y|\le 2m,\qquad
2\sum_{i\in X} t_i+\sum_{i\in Y}t_i\le 2m.
```
The second inequality follows by averaging the first.
