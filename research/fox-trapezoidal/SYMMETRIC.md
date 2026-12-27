# Log-concavity when one checkerboard graph is symmetric

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

For an alternating knot, Fox asks whether the absolute Alexander coefficients increase strictly to a single plateau and then decrease strictly. Stoimenow asks for log-concavity. See Conjectures 1.1 and 1.2 at <https://arxiv.org/pdf/2612.39215>. This note proves the stronger inequality under a symmetry assumption on one of the two checkerboard graphs. There is no bound on the number of connected components or on the coupling rank.

The earlier block determinant result in Section 4 of <https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex> proves the plateau assertion when one side is symmetric, and allows some other components of small coupling rank. We treat the symmetric case. The new step is to realize the whole four-variable refinement, up to a monomial and a constant, as a single tree polynomial with four balanced colors. This also gives all six coefficient inequalities of Boninger’s Conjecture 1.7, <https://arxiv.org/pdf/2608.28484>, under the same hypothesis.

## Statement

Let $K$ be an oriented non-split alternating link with a connected alternating diagram. Use Boninger’s convention for its Tait digraph $G$, with dual directed from left to right across the primal arrows. Let $A$ consist of the positive primal edges and $B$ of the negative dual edges, keeping all vertices. These two digraphs are balanced by Boninger’s Lemma 5.4. Call a digraph symmetric if for every two distinct vertices the numbers of edges from one to the other in the two directions agree.

**Theorem.** If $A$ or $B$ is symmetric, the absolute coefficients of the Alexander polynomial are log-concave with no internal zeros. Also the coefficients of Boninger’s Laurent polynomial $P_K(x,y,z,w)$ are log-concave without internal zeros on each line in direction $e_i-e_j$ with $i\ne j$. The same line inequalities hold after merging any disjoint groups of the variables, with arbitrary positive constant multipliers on the original variables.

The result includes loops, bridges and parallel edges. We use a polynomial obtained by forgetting some orientation data to explain the hypothesis and its limitation.

## A tree identity for every diagram

Take adjacent roots in $G$ and its dual. Let $T$ run over primal spanning trees. The dual edges complementary to $T$ form a tree in the dual graph. Direct both trees away from their roots. Let $a,b$ count the positive primal tree edges agreeing and disagreeing with the arrows of $G$, respectively. Similarly let $c,d$ count the negative dual tree edges according to their directions in the complementary tree. By the tree model of Boninger, including Proposition 4.9,
```math
 F(X,Y,Z,W)=\sum_T X^aY^bZ^cW^d=P_K(X^{-1},Y^{-1},Z,W).
```
Define the polynomial with the positive direction weights averaged by
```math
 F_{\rm av}(X,Y,Z,W)=F\left(\frac{X+Y}{2},\frac{X+Y}{2},Z,W\right).
```
Only the number $a+b$ of positive tree edges matters in this average.

Let $m$ be the number of positive edges of $G$. On the full dual graph make the following changes.

1. For every negative dual edge keep an arc in its given direction of weight $z$ and insert the reverse arc with weight $w$.
2. Subdivide every positive dual edge once. Give one half two opposite arcs of weight $2x$ each and the other half two opposite arcs of weight $2y$ each. The choice of which half has which label is arbitrary.

Let $\tau(x,y,z,w)$ be the polynomial counting directed trees of this graph away from the original dual root. The four colors are balanced. The $x,y$ arcs come in opposite pairs and the $z,w$ arcs are the balanced graph $B$ and its reversal. We have
```math
 \tau(x,y,z,w)=(4xy)^m F_{\rm av}(x^{-1},y^{-1},z,w).                 \tag{1}
```
To see this, forget the directions of a tree in the new graph. Each subdivision vertex has degree one or two. Remove the leaves at these vertices and suppress the degree-two subdivision vertices. The result is a dual spanning tree. Conversely each positive edge in that dual tree requires both its halves, of total weight $4xy$. For a positive edge outside the dual tree either half can be chosen to attach the new leaf, giving total weight $2(x+y)$. A subdivided loop also gives exactly the latter two choices. The old remaining edges retain their root directions in every lift. The $a+b$ omitted positive dual edges are exactly those in the primal tree, so the sum over the lifts is
```math
 (4xy)^m\left(\frac{2(x+y)}{4xy}\right)^{a+b} z^c w^d.
```
This proves (1).

## When the average leaves the polynomial unchanged

Use the block determinant from Section 2 of the cited block determinant draft, also given in Section 3 of Tomás Correia’s paper at <https://doi.org/10.5281/zenodo.25260751>. In the tree conventions above this is
```math
 F(X,Y,Z,W)=
 \det\begin{pmatrix}
 L_A(X,Y)& C\\
 -C^{\mathsf T}&L_B(Z,W)
 \end{pmatrix}.
```
The matrices on the diagonal are row Laplacians with one ground in each component. They use one weight along each given arrow and the other against it. The coupling $C$ is independent of the weights. In particular it suffices to check the averaging in the single block $L_A$.

If $A$ is symmetric each off-diagonal entry of $L_A$ is a multiple of $X+Y$, and the diagonals are determined before grounding by the zero row sums. Hence $F=F_{\rm av}$. Equation (1) now gives the exact identity
```math
 \tau(x,y,z,w)=(4xy)^m P_K(x,y,z,w).                                  \tag{2}
```
When $B$ is symmetric, apply the same construction with primal and dual roles exchanged. Subdivide the negative primal edges, use variables $z^{-1},w^{-1}$ on their halves with the same factors of two, and use $x^{-1},y^{-1}$ for the two directions of the positive primal edges. If there are $m'$ negative edges and $\tau'$ denotes the resulting four-color tree polynomial before substituting the reciprocals, the identical counting argument gives
```math
 \tau'(z^{-1},w^{-1},x^{-1},y^{-1})
 =\left(\frac{4}{zw}\right)^{m'} P_K(x,y,z,w).                      \tag{3}
```
Here the averaging is in the second pair of $F$. The reciprocal substitution reverses all exponents at once.

## Applying mixed volumes

A connected directed graph with separately balanced arc colors has a tree polynomial with log-concave coefficients and no internal zeros along any two-color exchange, even with the other counts fixed. For a proof by projected simplices and Alexandrov–Fenchel see <https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md>. Merging colors preserves balance, as does multiplying each color by a positive constant. The same result for the weighted sums follows first with rational multipliers by using parallel arcs and then by limits. Thus (2) and (3) give the asserted line inequalities. Monomial factors shift the indices, and a common reversal preserves the comparisons.

The centered absolute Alexander polynomial in half powers is $F(u,u^{-1},u^{-1},u)=P_K(u^{-1},u,u^{-1},u)$. This is a two-color merging. Since the tree polynomial is homogeneous, the exponent of $u$ moves by two along that exchange. The comparison therefore gives ordinary log-concavity in the consecutive Alexander degrees. The coefficients are reciprocal, so nonincreasing successive ratios give exactly the plateau shape, including a possible constant sequence.

Without symmetry, (1) still gives these inequalities after averaging one pair. The missing step is to compare the original coefficients to the averaged ones. Even a directed triangle with no coupling has $F(X,Y)=X^2+XY+Y^2$, while its average is $3(X+Y)^2/4$. Thus one cannot simply omit the symmetry hypothesis from (2).
