# An obstruction from incidence completions

**Partial result toward Erdős #713.** A cross geometry contained in a quadrilateral-free incidence graph saturating the row-degree bound cannot attain the [constant-degree upper bound for the mixed quadrilateral chain](linear-codegree-stability.md). This includes arbitrary restrictions of affine and projective planes, or of the coset incidence graph of a partial spread, followed by arbitrary deletions of cross edges. The two internal graphs are unrestricted subject to the paired condition.

More precisely, suppose a sequence of paired graphs approaches the constant-degree bound at a singleton fraction $r\in[61/100,5/8]$. Its quotient cross graph cannot be a subgraph of a quadrilateral-free incidence graph with $(c+o(1))Q^2$ rows, $(1+o(1))Q^2$ columns and $(c+o(1))Q^3$ edges, for a fixed $0<c\le1$, and with retained vertex sets of positive combined density. The conclusion also holds if a lower-order number of cross edges lie outside the incidence graph.

## Properties of the ambient incidence matrix

Write $F$ for the incidence matrix of such a parent graph, with the retained rows corresponding to paired groups and the retained columns to singletons. Its full row Gram matrix satisfies

```math
 FF^{\mathsf T}=J+QI+o_F(Q^2),
```

where $o_F$ refers to Frobenius norm. To prove this without assuming regular row degrees, first discard all edges incident to a row of degree more than $Q^{3/2}$. The row degree second moment is $O(Q^4)$ by counting column pairs, so this costs $O(Q^{5/2})$ edges. Actual cross edges lost this way can also be deleted at lower-order cost.

The off-diagonal entries of the remaining row Gram are zero or one. Cauchy–Schwarz on the column degrees forces all but $o(Q^4)$ of them to be one, and those column degrees concentrate in squared norm around $cQ$. On projecting away the row constants, the Gram has operator norm $o(Q^2)$: the off-diagonal error has Frobenius norm $o(Q^2)$ and the diagonal has norm at most $Q^{3/2}$. Applying the resulting centered row operator to the column constant vector shows that the row degrees have total squared deviation $o(Q^4)$ from $Q$. This proves the displayed Gram identity including its diagonal. The operator norm of $F-J/Q$ is $o(Q)$ as well. On the row complement this follows from the Gram bound, and on the row constant direction it follows from concentration of the column degrees and the edge count.

For the affine example, take all points and nonvertical lines of the plane over a field of order $Q$. Then $FF^{\mathsf T}=QI+J-H$, where $H$ has all-one blocks on the vertical fibers and Frobenius norm $Q^{3/2}$. The projective example has $FF^{\mathsf T}=QI+J$ and both part sizes $Q^2+Q+1$, by the plane incidence axioms. One can also use the cosets of $m=(c+o(1))Q$ pairwise disjoint directions in a vector space of order $Q^2$. Here a direction is a subspace of order $Q$, and distinct direction subspaces intersect only at zero. With the cosets as rows and the points as columns, every row has degree $Q$ and each point has degree $m$. Two cosets from different directions meet in exactly one point since the two direction subspaces span the vector space. Cosets in one direction are disjoint. This gives an ambient graph of the required density even if those directions cannot be extended to a full spread.

There is an additional restriction when the retained row and column sets have sizes $(a+o(1))Q^2$ and $(b+o(1))Q^2$. If $a+b>1$, the centered full restriction divided by $\sqrt Q$ has at least $(a+b-1)Q^2-o(Q^2)$ singular values tending uniformly to one among those counted. For this, pad the ambient column dimension by $o(Q^2)$ if needed to make it at least the row dimension. After removing the row constant mode, the scaled row Gram matrix differs from the identity by $o_F(Q)$. Thus all but $o(Q^2)$ of the row singular values are $1+o(1)$, uniformly after taking an error threshold tending slowly to zero. A singular-value decomposition writes $F/\sqrt Q$ as a matrix whose rows are orthonormal plus a matrix of rank $o(Q^2)$ and a matrix of norm $o(1)$, including the removed constant mode in the rank error.

The transpose of the matrix with orthonormal rows maps the retained row subspace isometrically into the ambient column space. Intersect its image with the retained column subspace. This leaves at least $(a+b-1)Q^2-o(Q^2)$ dimensions on which the restricted map is an isometry, and its norm is at most one. After the rank and norm errors and the two constant projections, at most $o(Q^2)$ of these singular values can leave an interval tending to one. This follows from the singular-value min–max principle for a rank perturbation and the norm bound for the other perturbation.

## The retained and discarded incidences

Use the [equality reduction](paired-spectrum-at-equality.md) to delete split cross edges and incomplete matchings at lower-order cost. Also delete any assumed lower-order set of cross edges outside the incidence graph. All these deletions preserve equality in the leading bound. Pass to limits $a,b$ of the retained densities, so $s=2a+b$, $n=(s+o(1))Q^2$, and $r=b/s$. Both densities are positive.

Let $F_X$ be the row restriction of $F$ to the paired groups $X$, keeping all columns, and write

```math
 F_X=C+D.
```

Here $C$ is the actual quotient cross matrix extended by zero to omitted columns, and $D$ records the discarded incidences. All entries are zero or one and the two supports are disjoint. From the normalized limiting cross degree $w$ on the paired groups, put

```math
 \omega=w\sqrt s,\qquad \rho=w^2/r=\omega^2/b,\qquad
 z=1-2\omega+\rho.
```

The row degrees of $C,D$ in units of $Q$ concentrate at $\omega,1-\omega$. On the kept columns, their degrees concentrate at $a\omega/b,a(1-\omega/b)$. On omitted columns the corresponding values are zero and $a$. Each concentration is in normalized mean square. For the actual cross matrix this follows from equality in the moment bounds. For its ambient restriction it follows from the operator-norm estimate for $F-J/Q$.

Let $P$ be the projection off the constants on $X$. Use the scaled Gram matrices

```math
 A=CC^{\mathsf T}/Q,\qquad G=DD^{\mathsf T}/Q,\qquad
 T_C=PAP,\qquad T_D=PGP.
```

The two-point spectrum from [equality](paired-spectrum-at-equality.md#the-two-point-cross-spectrum), in field units, has its positive value at

```math
 \lambda=\Lambda\sqrt s
 =\omega[1+(a/b)(1-\rho)].
```

Let $\theta=1-\omega/\lambda$ denote the required kernel fraction among the $|X|$ rows. In fact there is an orthogonal projection $\Pi$ on the positive spectral modes such that

```math
 \lVert T_C-\lambda\Pi\rVert_F=o(Q),
 \qquad \mathop{\rm rank}(I-\Pi)=(a\theta+o(1))Q^2.
```

Here is why the equality spectrum can be used in Frobenius norm. Center the kept columns as well. The projected singleton Gram identity from the [equality proof](paired-spectrum-at-equality.md#equality-and-parity-decomposition) bounds the resulting cross Gram on the columns by a bounded multiple of the identity plus $o_F(Q)$ after division by $Q$. The other summand in that Gram identity is positive semidefinite. Thus eigenvalues above any fixed larger constant have total squared mass $o(Q^2)$, by the min–max principle. Combined with the two-point empirical spectrum, this gives the Frobenius approximation for the doubly centered matrix. Removing the extra column centering adds a positive rank-one matrix with trace $o(Q)$, since the row degrees of $C$ concentrate. This proves the approximation for $T_C$ too.

The left-centered full restriction $PF_X/\sqrt Q$ has row Gram $P+o_F(Q)$ by the ambient identity. The Frobenius approximation for $T_C$ shows that the squared norm of $(I-\Pi)PC/\sqrt Q$ is $o(Q^2)$. Subtracting this negligible term from $(I-\Pi)PF_X/\sqrt Q$ gives

```math
 \mathop{\rm tr}((I-\Pi)T_D)=(a\theta+o(1))Q^2.
```

The full trace of $T_D$ is $(a(1-\omega)+o(1))Q^2$, by counting discarded incidences and removing the constant mode. Also $\lVert T_D\rVert_F=O(Q)$: the discarded graph is quadrilateral-free, its off-diagonal codegrees are at most one, and its degrees are bounded by the ambient degree second moments. We conclude

```math
 \frac{\mathop{\rm tr}(T_C T_D)}{Q^2}
 =\lambda a(1-\omega-\theta)+o(1)
 =a\omega(1-\lambda)+o(1).
```

## A second evaluation of the trace

Two distinct rows cannot have a common neighbor in both $C$ and $D$. Sharing different columns would give a quadrilateral in the ambient graph, and sharing the same column contradicts disjointness of the edge sets. Consequently the uncentered trace $\mathop{\rm tr}(AG)$ comes entirely from the diagonal degrees and satisfies

```math
 \mathop{\rm tr}(AG)/Q^2=a\omega(1-\omega)+o(1).
```

Let $e$ be the unit constant vector on the rows. The column degree second moments give

```math
 e^{\mathsf T}Ae=(a\rho+o(1))Q,\qquad
 e^{\mathsf T}Ge=(az+o(1))Q.
```

In addition $\lVert PAe\rVert=o(Q)$. Indeed $C^{\mathsf T}e$ is close in Euclidean norm to a constant on the kept columns and zero elsewhere. Applying $C$ to that constant vector gives the row degree vector, which is itself close to constant. The error bounds follow from the two degree concentrations and $\lVert C\rVert=O(Q)$, by domination by $F$. The same domination gives $\lVert PGe\rVert=O(Q)$.

Expand the uncentered trace in the constant direction and its complement. The two off-diagonal terms contribute $2\langle PAe,PGe\rangle=o(Q^2)$, so

```math
 \frac{\mathop{\rm tr}(T_C T_D)}{Q^2}
 =a\omega(1-\omega)-a^2\rho z+o(1).
```

Equating the two trace limits gives $\omega(\lambda-\omega)=a\rho z$. By the formula for $\lambda$ and $\omega^2/b=\rho$, this forces $z=1-\rho$. Hence $\omega=\rho$ and $b=\rho$.

Thus equality requires only $o(Q^3)$ deletions from the full restriction to the kept rows and columns. But at these densities

```math
 a+b=\rho\frac{1+r}{2r}>1,
 \qquad
 \lambda=b+a(1-b)<1.
```

The inequalities use the [constant-profile bracket](linear-codegree-stability.md#constant-degree-profiles-as-an-upper-bound) $0.936\le\rho\le0.95$, $r\le5/8$, and $a<1$. The full restriction therefore has a positive fraction of centered singular values tending to one. A lower-order number of edge edits gives only $o_F(Q)$ difference in field units and preserves this spectral mass. That contradicts the required spectrum at $0$ and $\lambda<1$. This proves the obstruction.

The argument excludes equality for this broad incidence construction route. It leaves open the unrestricted extremal coefficient and cross geometries without an ambient completion of this density.
