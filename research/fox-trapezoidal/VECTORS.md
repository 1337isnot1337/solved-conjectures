# Balanced vector lists and a rank-two comparison

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

This note extends the result for one pair of three-marked graphs at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fox-trapezoidal/FIRST.md>. Either side can now be a collection of graphs. We impose a restriction on the number of nonsymmetric two-by-two responses. We prove the coefficient comparisons of Boninger’s Conjecture 1.7, <https://arxiv.org/pdf/2608.28484>, under that restriction and the factorization below. They leave open the Alexander specialization needed for Fox’s conjecture.

## Balanced vectors

Let $a_e$ be a finite spanning list in a real space $E$ of dimension $r$ with a fixed volume form. Partition the list into nonempty colors. Assume the sum within each color is zero. Fix a generic vector $\xi$ in $E$, outside all proper subspaces spanned by sublists. Count the bases $I$ of the list for which $\xi$ is a strictly positive linear combination of the basis vectors, with weight
```math
 |\det(a_i:i\in I)|\prod_{i\in I}x_{c(i)}
```
where $c(i)$ denotes the color. In dimension zero include the empty basis with weight one in standard volume.

**Lemma.** The sum of these weights is independent of the generic vector. Its coefficients are log-concave along exchanges between two colors with all other counts fixed, with no internal zeros. Colors can be merged.

Here are the details of the volume argument, extending the graph version at <https://github.com/1337isnot1337/solved-conjectures/blob/e0cc701430675253c57b34c671426eaedad4d4b6/research/fox-trapezoidal/LEVELS.md>. Write $m$ for the list size, $s$ for the number of colors, $m_j$ for their sizes, and $A$ for the matrix with columns $a_e$. Take
```math
 V=\mathbb R^m/\mathrm{im}(A^{\mathsf T}),\qquad
 Q_j=\mathrm{conv}\{\bar e_i:c(i)=j\},
```
where $\bar e_i$ denotes the image of the corresponding standard basis vector. Give $V$ the quotient measure, using standard measure upstairs and the dual volume on the subspace parametrized by $A^{\mathsf T}u$ for $u\in E^*$. The color totals are well-defined by balance and map onto $\mathbb R^s$. Use standard measure on the totals to induce measure on their common kernel $W$, of dimension $m-r-s$. Translate the $Q_j$ into $W$ when taking volumes.

For positive $y_j$ the Minkowski sum with scales $y_j$ is, before translation, the image of the nonnegative vectors with these totals. For any representative $z$ of such a point maximize $\langle \xi,u\rangle$ subject to $z-A^{\mathsf T}u\ge0$. The feasible set is bounded by balance and spanning. Indeed any recession direction has every pairing with the columns nonpositive, hence zero. At a maximizing vertex the normal cone contains $\xi$. By genericity a basis of tight constraints has normals spanning $\xi$ with positive coefficients. The optimum is unique, since every constraint of this basis must also be tight at any other optimum. The maximizing residual $z-A^{\mathsf T}u$ therefore depends only on the quotient point. Conversely any nonnegative representative zero on such a basis is maximizing.

For a fixed basis $I$ the residual coordinates off $I$ identify $V$ with a coordinate space. In these coordinates the measure on $V$ is ordinary measure times $|\det A_I|$, by adjoining the columns of $A^{\mathsf T}$ to the coordinate vectors off $I$. There is at least one omitted index of each color, since all vectors of one color are dependent. Eliminate one such coordinate per color to fix the totals. The cell volume in $W$ is
```math
 |\det A_I|\prod_j \frac{y_j^{b_j(I)}}{b_j(I)!},
 \qquad b_j(I)=m_j-1-|\{i\in I:c(i)=j\}|.
```
Different cells meet only on lower-dimensional faces, by uniqueness of the residual and the additional zero coordinate there. Thus summing gives the volume of the Minkowski sum. Its coefficients in these divided powers are the normalized mixed volumes. This proves independence and gives log-concavity by Alexandrov–Fenchel, since the compared counts correspond to exchanging the two bodies in the opposite direction. To exclude internal zeros add a small ball to each body, apply log-concavity between any pair of positive endpoints and pass to the limit. Merging preserves the balance assumption. For the mixed-volume convention and inequality see Section 2.1 at <https://arxiv.org/pdf/2609.33651>.

For a weakly connected directed graph with balanced colors, use the arc vectors $e_u-e_v$ for $u\to v$ in the zero-sum vertex space in grounded coordinates. The lemma counts inward trees. Indeed take generic $\xi$ positive except at a prescribed root, where it is negative. On a tree the flow across each edge has to send the positive total of the component away from the root toward the root. Tree determinants have absolute value one. We can use any generic vector once we know the sum is independent of it.

## The quotient by two columns

Take weakly connected directed graphs indexed by $i$, each with balanced colors. Let $E_i$ be its zero-sum vertex space in grounded coordinates, $L_i$ its grounded row Laplacian with variables for the colors, and $T_i=\det L_i$. Give each graph three labels $a_i,b_i,c_i$, which are vertices and need not be distinct. Put
```math
 U_i=(e_{a_i}-e_{c_i},e_{b_i}-e_{c_i}),\quad
 P_i=T_i U_i^{\mathsf T}L_i^{-1}U_i,\quad
 D_i=\frac{\det P_i}{T_i},\quad
 b(P,Q)=\tfrac12\mathrm{tr}(\mathrm{adj}(P)Q).
```
These formulas can be used first at positive variables, so every inverse exists. The two-by-two determinant has polarization $b$. The matrix $P_i$ is polynomial by the adjugate identity. With three distinct labels $D_i$ counts trees after identifying the three vertices. Otherwise it vanishes.

Choose signs $\sigma_i$ and stack the two-column matrices $\sigma_i U_i$ vertically to form $U$. Assume its columns are independent. Project all the arc vectors to the quotient
```math
 \left(\bigoplus_i E_i\right)\big/\mathrm{im}(U)
```
and measure a basis by adjoining the two columns of $U$ to arbitrary lifts and taking the absolute determinant. Write $P_i^\sigma=P_i$ for $\sigma_i=1$ and $P_i^\sigma=P_i^{\mathsf T}$ for $\sigma_i=-1$.

**Proposition.** The balanced-vector sum of the projected arcs is
```math
 \sum_i D_i\prod_{\ell\ne i}T_\ell
 +\sum_{i\lt j} 2 b\big(P_i^\sigma,(P_j^\sigma)^{\mathsf T}\big)
                              \prod_{\ell\notin\{i,j\}}T_\ell .       \tag{1}
```

**Proof.** First keep distinct color sets on separate graphs. A basis in the quotient uses at most $\dim E_i$ vectors from each graph. The deficits sum to two. Let $I$ consist of the one or two deficient graphs. The other graphs use full bases. Modding out their spaces leaves the direct sum for $I$ quotiented by the two restricted columns. These columns must still have rank two, since otherwise the full bases would already be dependent in the original quotient. The absolute determinant factors by expanding along the full bases.

For the positivity test, project the generic target to this smaller quotient. The coefficients on the deficient graphs are determined there. Subtract their contributions. The residual lies in the embedded sum of the full spaces and determines a target in each of them. Each target is generic for its list. Indeed an exceptional target would put the original vector in a proper span by using the selected deficient vectors, a smaller span on one full graph and all the other full graphs. Thus the sums over the full graphs factor as $\prod_{\ell\notin I}T_\ell$ by the lemma, independently of the choices made in the smaller quotient.

For one deficient graph the quotient identifies its three labels, proving the first term. For two with opposite signs, say $i,j$, the quotient glues their like labels. In detail, begin by identifying $c_i,c_j$ as the common ground. The two relations now identify $a_i,a_j$ and $b_i,b_j$. When independent these two vertex differences form a forest and can be completed to a lattice basis. Consequently the quotient measure is the ordinary grounded measure on the glued graph. This argument works with coincident labels. For equal signs, negate all arc vectors of one graph, say $j$, by applying minus the identity on $E_j$. This changes the quotient to the opposite-sign case and reverses that graph’s arrows. Its Laplacian transposes by balance, so $T_j,D_j$ stay fixed and $P_j$ transposes.

For opposite signs the full glued tree determinant is
```math
 T_i T_j \det(P_i/T_i+P_j/T_j)
 =D_iT_j+T_iD_j+2b(P_i,P_j).
```
Indeed for $L=\mathrm{diag}(L_i,L_j)$ and the two relation columns $R$ this determinant is $\det L\det(R^{\mathsf T}L^{-1}R)$. To see this, complete $R$ to a unimodular matrix $H$ and express the Laplacian as $H^{-1} L H^{-\mathsf T}$. The lower principal block is the quotient Laplacian in a lattice basis, and the complementary block of the inverse is $R^{\mathsf T}L^{-1}R$. Apply the complementary-minor identity. The same proof gives the formula for $D_i$ in the single-graph case. Since the deficits are recorded by the color degrees, only the mixed term is needed here. If the two restricted columns have rank below two, both responses kill a common nonzero vector on the left and right, so the mixed term vanishes as required. Together with invariance of $b$ under simultaneous transpose, this proves (1). Colors may now be merged.

## A coefficient comparison

Let the graphs be divided into two groups $A,B$. Within $A$ use colors $X,Y$ for the two directions of an Eulerian digraph, and within $B$ use $Z,W$ in the same way. Use block diagonal Laplacians $L_A,L_B$ of sizes $p,q$. Suppose the coupling factors as
```math
 C=U_A J U_B^{\mathsf T},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},
```
where $U_A,U_B$ each consist of a vertical stack of the indicated $U_i$ with arbitrary individual signs, and both have rank two. For each group put
```math
 T_A=\prod_{i\in A} T_i,\quad
 P_A=\sum_{i\in A}P_i\prod_{\ell\in A\setminus\{i\}}T_\ell,\qquad
 D_A=\det(P_A)/T_A ,
```
and similarly for $B$. Define
```math
 F=\det\begin{pmatrix}L_A&C\\-C^{\mathsf T}&L_B\end{pmatrix}
   = T_A T_B + M + D_A D_B,\qquad
 M=2 b(P_A,P_B^{\mathsf T}).
```
The expansion follows by a Schur complement and the two-by-two identity $J P J^{\mathsf T}=\mathrm{adj}(P^{\mathsf T})$. In particular the individual stack signs in $C$ cancel out in this expansion.

**Theorem.** If at most two matrices $P_i$ among both groups are nonsymmetric, the coefficients of $F(x^{-1},y^{-1},z,w)$ are log-concave with no internal zeros on every two-variable exchange line. This gives Boninger’s Conjecture 1.7 for diagrams with these block data.

**Proof.** Use (1) on the combined list with new signs, independent of those used to write $C$. If two nonsymmetric matrices occur in the same group, give them opposite signs. If in different groups, give them equal signs. Other signs are arbitrary. In a term involving any symmetric response, either choice of transpose gives the same polarization. In (1) the terms involving only deficits in $A$ therefore give $D_A T_B$ by expansion of $\det P_A$, and those in $B$ give $T_A D_B$. One deficit in each group gives $M$. Thus
```math
                            D_A T_B+M+T_A D_B                          \tag{2}
```
has the log-concavity and support properties of the balanced-vector lemma. This is the key use of the restriction on nonsymmetric matrices.

Exchanges within one pair preserve the layer. The middle layer is the same in (2) and $F$. Each of the outer layers is a product in disjoint variables. Each individual factor has the two-color inequalities by (2), since each occurs there paired with a nonzero factor. Indeed the two $D$ factors are nonzero at unit weights, where the Laplacians are positive definite and both stacks have rank two. Reversing the first pair of exponents does not change these comparisons.

Take exponents $\alpha,\beta$ of degrees $p-1,q-1$ and coordinate unit vectors $e,f$ in the respective pairs. Applying the lemma to (2) gives
```math
 M[\alpha,\beta]^2\ge
 \big(T_A[\alpha+e]D_B[\beta-f]\big)
 \big(D_A[\alpha-e]T_B[\beta+f]\big).
```
Regrouping the four scalars gives the desired comparison in $F$ in direction $(e,f)$, an exchange after inversion of the first pair. This also excludes an internal zero, as the line has at most three positions. There are no other nontrivial comparisons.

If three nonsymmetric responses occur, making all same-group pairs opposite and all different-group pairs equal is impossible. Formula (1) still holds for every choice of signs, but this construction need no longer produce (2). The argument does not assert a classification of all rank-two couplings or a counterexample to log-concavity.
