# Splitting a vertex between the two directions

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

For an alternating link, Stoimenow asks for log-concavity of the absolute Alexander coefficients. Fox asks whether they increase strictly to a plateau and then decrease strictly. See Conjectures 1.1 and 1.2 in <https://arxiv.org/pdf/2612.39215>. We prove the stronger inequality for diagrams satisfying a condition on the positive part of a checkerboard graph, and also for the dual condition on the negative part. All six coefficient inequalities in Conjecture 1.7 of Boninger, <https://arxiv.org/pdf/2608.28484>, hold in these cases.

Only the first of the three kinds of pieces below must have symmetric edge multiplicities. There is no bound on the total coupling rank, the number of pieces, or their sizes. Section 4 of the [block determinant draft](https://github.com/Instanton31/fox-trapezoidal-conjecture/blob/a54da8f7825296b8f55dcaadd29ee4c81bb02625/papers/05-boninger-block-determinant/fox-boninger.tex) gives the plateau assertion under a broader rank hypothesis. We strengthen the coefficient inequalities on the class below.

## Checkerboard data

Use a connected oriented alternating diagram of a nonsplit link. Use the directed checkerboard graph $G$ of Boninger and its dual, oriented from left to right across each primal arrow. Take the subgraphs $A$ of positive primal edges and $B$ of negative dual edges, including isolated vertices. Both are balanced by Boninger's Lemma 5.4. Write $U,V$ for the edge-by-vertex incidence matrices on the full primal and dual graphs in corresponding edge order, using head minus tail. Thus $U^{\mathsf T}V=0$. Loop contributions cancel in these incidence matrices.

Separate $A$ at connected components and, optionally, at one-vertex sums. Such a split partitions the edges into two connected subgraphs meeting at just one vertex. All the pieces remain balanced, since each piece is balanced away from the common vertex and every imbalance sums to zero. Loops can be made separate pieces. Ground one vertex in each resulting piece and one per connected component of $B$.

Let $U_i$ be the incidence on piece $i$ of $A$, with its ground column dropped, and let $V_i$ be the full dual incidence restricted to the corresponding edges. Use $J$ to denote the nonground vertices of $B$ and put
```math
 C_i=U_i^{\mathsf T} V_{i,J}.
```
Let $L_i(X,Y)$ be the grounded row Laplacian with forward weight $Y$ and reverse weight $X$. Use $L_B(Z,W)$ with forward weight $W$ and reverse weight $Z$.

We use the block determinant in Section 2 of the cited draft and Section 3 of [Correia's paper](https://doi.org/10.5281/zenodo.25260751). Write $L_A=\mathrm{diag}_i L_i$ and stack the $C_i$ to form $C$. In these coordinates the four-variable polynomial is
```math
 P_K(x,y,z,w)=
 \det\begin{pmatrix}
 L_A(x^{-1},y^{-1})& C
 \\ -C^{\mathsf T}& L_B(z,w)
 \end{pmatrix}.                                                     \tag{1}
```
Indeed the grounded potentials in the original formula can be replaced by the independent potential differences within each one-vertex summand. This change of coordinates and its inverse are integral, by adjusting the potential of each piece at the point where it is attached. Congruence by this change has determinant factor one. The formula for $C_i$ follows by applying the change to the incidence. In particular the grounds can be chosen separately in each piece.

## Statement

**Theorem.** Suppose each piece $i$ of $A$ satisfies one of the following conditions.

1. For each pair of distinct vertices the numbers of arrows in the two directions are equal.
2. $C_i=0$.
3. Choose a ground $g_i$. Write $h_i$ for the sum of the unit vectors at the heads of all nonloop arrows leaving $g_i$, counted with multiplicity. One may instead take the tails of all nonloop arrows entering $g_i$. There are vertices $r_i,s_i$ of the same connected component of $B$ and a real number $\lambda_i$ such that
```math
                      C_i=\lambda_i h_i(e_{r_i}-e_{s_i})^{\mathsf T}.   \tag{2}
```
The last difference is in grounded coordinates. For example a pair of marks on a directed cycle gives this condition if the marks are adjacent and the coupling is a product of the two marked differences.

Then $P_K$ is a positive constant times a Laurent monomial times an inward tree polynomial with four separately balanced colors, allowing a product of tree polynomials on different components. Its coefficients are log-concave with no internal zeros along exchanges of two variables with the others fixed. These comparisons still hold after merging any groups of variables with arbitrary positive constant multipliers. In particular the absolute Alexander coefficients are log-concave with no internal zeros.

If the conditions instead hold for pieces of $B$ with the transposed coupling, the tree representation holds for
```math
                 P_K(z^{-1},w^{-1},x^{-1},y^{-1}).
```
All the coefficient conclusions above still hold for $P_K$ itself.

## A piece satisfying (2)

First work at positive values of the variables. Eliminate the first diagonal block in (1). Piece $i$ contributes determinant $\det L_i(x^{-1},y^{-1})$ and adds
```math
                    C_i^{\mathsf T} L_i(x^{-1},y^{-1})^{-1} C_i       \tag{3}
```
to the last diagonal block. Write $p_i$ for the size of $L_i$ and set
```math
                  K_i=xy L_i(x^{-1},y^{-1}).
```
This uses forward weight $x$ and reverse weight $y$. A piece of kind 2 can simply be counted by its separate tree polynomial $\det K_i$, costing the factor $(xy)^{p_i}$.

For a piece of kind 3 we can assume $\lambda_i\ne0$ and $r_i\ne s_i$. Add a copy of all its nonground vertices. On these vertices and $r_i$ put the forward arrows of the piece, replacing $g_i$ by $r_i$, with weight $\lambda_i^2 x$. On the same new vertices and $s_i$ put all the reversed arrows, replacing $g_i$ by $s_i$, with weight $\lambda_i^2 y$. Each color is separately balanced.

For the outgoing convention the internal block is $\lambda_i^2 K_i$. The row from $r_i$ into the new vertices is $-\lambda_i^2 x h_i^{\mathsf T}$ and the column from the new vertices to $s_i$ is $-\lambda_i^2 y h_i$. Eliminating the internal vertices therefore gives the off-diagonal entry
```math
                 -\lambda_i^2 xy\, h_i^{\mathsf T} K_i^{-1} h_i .
```
The ungrounded two-terminal matrix has row and column sums zero, since these properties survive a Schur complement. So either off-diagonal entry determines the entire matrix. In the incoming convention the entry in the opposite direction uses the incoming vector on both sides and gives the same calculation. Thus the update is exactly (3), even after grounding. The internal determinant differs from the determinant factor in (1) by $(\lambda_i^2 xy)^{p_i}$.

## All symmetric pieces at once

Let $S$ be the union of the edges assigned to kind 1. Let $m$ be their number and $p$ the sum of the corresponding $p_i$. Use the block incidence $U_S$ with the chosen independent grounds, and let $V_S$ denote the full dual incidence restricted to $S$. Form the graph on the dual vertices consisting of all of $B$ and the duals of the edges of $S$. Keep the two directions in $B$ with their stated weights. Subdivide each edge dual to $S$ once. On one half use two opposite arrows of weight $2x$ and on the other use two opposite arrows of weight $2y$. Add the pieces of kind 3 as above. These additions do not join distinct components of $B$.

Use one ground per connected component of this graph. For the original dual vertices first use the coordinates $v$ grounded once per component of $B$ and then add constants $t$ on these components, omitting one constant per connected component of the enlarged graph. Choose the latter ground among the grounds of $B$ in that component. This is again an integral change with integral inverse. The dual differences on $S$ are
```math
                        E v + Q t,\qquad E=V_{S,J}.
```
Here $Q$ is the incidence on the components of $B$ with one ground per component after adjoining the dual edges of $S$. It has full column rank. We need
```math
                         \mathrm{im}\,Q=\ker U_S^{\mathsf T}.           \tag{4}
```
To see inclusion, the constants have zero differences on the edges of $`B`$. The relation $`U^{\mathsf T}V=0`$ gives zero divergence on all the positive primal edges for these dual differences. A circulation on a one-vertex sum restricts to a circulation on each summand, so the restriction to $`S`$ lies in the indicated kernel. Conversely, extend a circulation on $`S`$ by zero on all other primal edges. It is still a circulation, hence it is given by differences of dual potentials. Indeed $`\mathrm{im}\,V=\ker U^{\mathsf T}`$ follows from the inclusion and Euler's formula for the connected plane graph. These potentials are constant on each component of $`B`$. Subtracting the omitted constants has no effect on the differences within $`S`$. This proves (4), including the case of loops. In particular $`Q`$ has $`m-p`$ columns.

Eliminate the vertices of kind 3 first. Their updates depend only on differences within components of $B$, so they involve $v$ alone. Eliminating the subdivision vertices contributes $[2(x+y)]^m$ to the determinant and gives the quadratic form
```math
              \tau\,\|Ev+Qt\|^2,\qquad \tau=\frac{2xy}{x+y}.
```
This follows by taking the Schur complement at each vertex of degree two and also holds for a subdivided loop. The $t$ block now contributes $\tau^{m-p}\det(Q^{\mathsf T}Q)$. After eliminating it we have added to the $v$ block
```math
        \tau E^{\mathsf T}U_S(U_S^{\mathsf T}U_S)^{-1}U_S^{\mathsf T}E,
```
by the orthogonal projection in (4). Since the symmetric pieces have joint Laplacian $\tau^{-1} U_S^{\mathsf T}U_S$ in (1), this is precisely the sum of (3) over those pieces. The ratio of determinant factors from the auxiliary graph to those in (1) is
```math
 \frac{[2(x+y)]^m\,\tau^{m-p}\det(Q^{\mathsf T}Q)}
      {\tau^{-p}\det(U_S^{\mathsf T}U_S)}
    =(4xy)^m\frac{\det(Q^{\mathsf T}Q)}{\det(U_S^{\mathsf T}U_S)} .
```
Empty determinants are one and an empty incidence has zero projection. All matrix identities obtained at positive arguments give Laurent polynomial identities.

## Coefficients

The balanced-color tree theorem follows from the projected simplex formula and Alexandrov–Fenchel. See [the volume proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md). Identify one ground from each connected graph to realize a product of tree polynomials. Merging colors preserves balance. Positive real multipliers on colors or on whole balanced subgraphs can be approximated by rational multipliers, which are handled by parallel copies after clearing denominators. Support is unchanged throughout since the terms have positive weights. A fixed Laurent monomial and positive scalar do not change any comparison.

The centered unsigned Alexander polynomial in powers of $u^2$ is $P_K(u^{-1},u,u^{-1},u)$. This merges the variables in two groups, giving the asserted ordinary log-concavity in consecutive degrees. The symmetry under coefficient reversal then gives the strict increase to a plateau and strict decrease.

For the dual case substitute $(z^{-1},w^{-1},x^{-1},y^{-1})$ in (1) and interchange the two blocks of rows and columns. The diagonal blocks become $L_B(x^{-1},y^{-1})$ and $L_A(z,w)$. The coupling changes to $-C^{\mathsf T}$, with the overall sign immaterial. The same argument applies since the dual incidence relation and the circulation-space equality used above hold with primal and dual interchanged. The substitution permutes the two pairs of exponents and negates all four. It therefore takes every exchange line to an exchange line with the order reversed. For a merger of variables in $P_K$, use the permuted groups and the reciprocals of the positive multipliers in the transformed polynomial, then invert each group variable. This again reverses the coefficient lines and preserves log-concavity and the absence of internal zeros.
