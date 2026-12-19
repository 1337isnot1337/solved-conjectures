# Discriminant forms of the two eigenspaces after deleting adjacent stars

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Rooted notation](../README.md) · [Prior work and checks](SOURCES.md)

## Result and input

Suppose $A$ is the adjacency matrix of an $`\mathop{\mathrm{srg}}(99,14,1,2)`$.
Set $`S=I+2A-J`$ and $`r=\mathop{\mathrm{rank}}_{\mathbb F_7} S`$.
We use [c9917's edge theorem](https://github.com/1337isnot1337/solved-conjectures/blob/232bc16038d21a2d99fa59ed958e6cb8f413d895/research/conway-99-residual-roots/EDGE.md) from [PR 1997](https://github.com/1337isnot1337/solved-conjectures/pull/1997).
For every edge $`e=pq`$, the 27 full columns of $S$ indexed by $`\Gamma[p]\cup\Gamma[q]`$ have rank 25 over $`\mathbb F_7`$. The principal submatrix on the same indices can have smaller rank.
That work also transports the eigenvector classes to the 72-site exterior. Here we determine the ordinary Gram factors and their forms after the canonical extension at seven.

Let the third vertex of the triangle on $pq$ be $x$.
Write $P,Q$ for the sets of twelve other neighbors of $p,q$ respectively.
Each is internally matched, and there is a perfect matching between them. For example a point in $P$ is nonadjacent to $q$, and one of their two common neighbors is $p$, so exactly one is in $Q$.
Index $Q,P$ so that cross edges join equal indices and write $\pi,\tau$ for the mate permutations on $Q,P$ respectively.
As in [Zhang's edge complement](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/edge-complement.md), their union is a collection of alternating cycles of lengths $2m$, counting a doubled edge as length two. The half-lengths form a partition of six. Let $a$ count its even parts.

Root at $p$. In the integral kernel $K$ of rank 70, impose zero on $Q$ both on a vector and on its image by the outer adjacency $B$. The resulting lattice $K_e$ has rank 48. Its integral $-4,3$ eigenspaces $D_e,T_e$ are the full integral eigenfields vanishing on both closed neighborhoods.
The local Smith factors of their ordinary Gram matrices are as follows.

| Lattice | Units | Valuation one | Valuation two |
| --- | ---: | ---: | ---: |
| $K_e$ | $48-2a$ | 0 | $2a$ |
| $D_e$ | $44-r$ | $r-25-2a$ | $2a$ |
| $T_e$ | $54-r$ | $r-25-2a$ | $2a$ |

There are no higher factors. The index of $`D_e\perp T_e`$ in $K_e$ is $`7^{r-25}`$.
Adjoining seven times the local dual to $K_e$ makes it unimodular. Each even part then contributes one extra anisotropic plane to **each** of the two eigenvector class spaces. We identify these planes explicitly below.

These are necessary conditions. No graph automorphism, rank exclusion or choice of a translated minimum is assumed.

## The restriction of the integral images

Use the root $p$ with anchors $`Y=\Gamma(p)`$, outer set $X$, incidence $N$ and mate permutation $M$.
The twelve sites $Q$ correspond to pairs $`\{q,P_i\}`$.
Use the maps on the rooted integral kernel $K$

```math
F_-=3I-B,\qquad F_+=4I+B,\qquad
\phi:K\longrightarrow V=\{t\in\mathbb Z^{12}:\sum t_i=0\},\quad u\longmapsto u|_Q.
```

The images of $F_-,F_+$ lie in the respective integral eigenspaces $E_-,E_+$ of ranks $30,40$.
By the [rooted equations](../README.md) they are seven times the two orthogonal projectors on $K$.
The rank-48 claim for $`K_e=\ker(\phi,\phi B)`$ will follow below.

Let $`\Pi=I-N^\mathsf T(NN^\mathsf T)^{-1}N`$. The matrix $`G=NN^\mathsf T=11I+J-M`$ is nonsingular modulo seven, so $K$ is unimodular at seven and $\Pi$ is defined there. We claim that the puncturing of $`\ker S`$ to $X$ is the kernel of $`F_-\Pi`$ over $`\mathbb F_7`$.
Indeed the whole row space of $N$ extends by the anchor relations $`(I+2A)e_i`$.
For the remaining part $`u\in\ker N`$, extension by zero already gives zero entries of $Su$ at the root and anchors.
Any adjustment supported on the closed star must therefore be in the kernel of the principal star matrix. This is the single root relation because $`S_{YY}=I+2M-J`$ is invertible there.
Finally $`(I+2B)u=-2F_-u`$ modulo seven, proving the claim.

Consequently the common image $`C=F_-K\bmod 7=F_+K\bmod 7`$ has dimension $`k=r-14`$. Indeed the punctured kernel has dimension $`99-r-1`$.
By the edge column rank, its subspace supported on $Q$ has dimension $2-1=1$. Since $`F_-\Pi`$ is symmetric, the restriction of $C$ to $Q$ therefore has dimension $12-1=11$.
Thus each $`\phi F_\pm`$ is onto $V$ over the 7-adic integers, by lifting a unit minor. It is also onto over the rationals.
In particular the kernels $`E_{\pm,e}=E_\pm\cap\ker\phi`$ have ranks 19 and 29. Their rational direct sum is the kernel of $`(\phi,\phi B)`$ since the eigenvalues are distinct.

Write $F$ for either map, $F'$ for the other, $U$ for the corresponding eigenspace lattice, and $U_e$ for its edge section.
Inclusion induces an isomorphism

```math
U_e/F K_e\ \simeq\ U/F K .
```

Both quotients are killed by seven. Work locally there.
Surjectivity follows because any restriction to $Q$ can be canceled with an image of $F$.
For injectivity suppose $`Fv\in U_e`$. Subtract $`F'w`$ from $v$ with $`\phi F'w=\phi v`$.
The resulting vector has zero restriction, and its $F$-image is unchanged since $`FF'=0`$. It therefore also has zero restriction after applying $B$, as required.

The group on the right has dimension $`\mathop{\mathrm{rank}} U-k`$, since $U$ is primitive in $K$ and $FK$ reduces to $C$.
The index of $`U_e\perp U'_e`$ in $K_e$ is $`[FK_e:7U_e]`$ by applying $F$, where $U'_e$ is the opposite eigenspace section. This gives the claimed $`7^{k-11}`$.

## Local discriminant calculation

Use the ordinary metrics over the 7-adic integers. Let $\phi^t$ denote the adjoint into $K$, given by extending by zero and applying $\Pi$. On $V$ put $`L=\phi\phi^t`$ and $`L_\pm=\phi F_\pm\phi^t`$.
The [rooted projector formulas](../README.md) or direct substitution using $`G^{-1}=(11I+M)/120-J/240`$ give

```math
L=\frac{109I-\tau}{120},\qquad
L_-=\frac{21I-8\pi-\tau}{8},\qquad
L_+=\frac{56I+15\pi+\tau}{15}.
```

Indeed $N$ maps a zero-sum vector supported on $Q$ to its copy on $P$, and the principal adjacency on $Q$ is $\pi$. In particular $`L_-+L_+=7L`$ and $L$ is invertible modulo seven.

The kernel of $`\pi+\tau`$ is immediate along a cycle. In cyclic order beginning at a $\tau$-edge, the relation forces the value two steps on to be the negative of the starting value. For an odd half-length the vector vanishes on that cycle. On each cycle with even half-length $m$, the two patterns $`(u,v,-u,-v)`$ repeated around the cycle span a plane in $V$. The basis from the two unit seeds has Gram matrix $mI$, unimodular at seven.
On their orthogonal sum of dimension $2a$ we have $`\tau=-\pi`$. Thus $L_-$ and $L_+$ are both seven times invertible matrices there, as seen by taking $\pi$-eigenvalues $`\pm1`$.
On the orthogonal complement both are invertible, since their kernels modulo seven are exactly the solutions of $`\pi z=-\tau z`$ enumerated by the same cycle recurrence.

The map $`(\phi,\phi F_-)`$ is onto $`V\oplus V`$ integrally at seven. We can set the second coordinate arbitrarily and then correct the first using $`F_+K`$. Its kernel is $K_e$. Thus the image of its adjoint is the primitive orthogonal complement of $K_e$ in $K$.
Its Gram operator and the Schur complement of its first block are

```math
\begin{pmatrix} L&L_-\\L_-&7L_- \end{pmatrix},
\qquad 7L_- - L_-L^{-1}L_- = L_-L^{-1} L_+ .
```

The latter has $2a$ factors of valuation two and all others units. The nonunit factors pass to $K_e$ by primitivity in the unimodular lattice $K$.

Finally $`FK=7U^*`$ locally, since every integral functional on the primitive $U$ extends to $K$. Thus $U$ has elementary discriminant at seven of dimension $k$, and the reduction of $FK$ is its whole radical modulo seven.
Because $\phi$ maps this radical onto $V$ modulo seven, the edge kernel still surjects onto the nondegenerate quotient of $U$ modulo seven. Its Gram rank there is therefore $`\mathop{\mathrm{rank}} U-k`$.

For the determinant, the Gram operator of the adjoint of $`\phi|_U`$ is $`L_F/7`$, where $`L_F=\phi F\phi^t`$.
In a basis of $U$ starting with a basis of $U_e$ and completed by lifts of a basis of $V$, the corresponding block of the inverse Gram matrix is the inverse Schur complement. Unimodularity of $V$ therefore gives

```math
v_7(\det U_e)=v_7(\det U)+v_7(\det (L_F/7))=k-11+2a.
```

No factor can have valuation above two. Extend any functional on $U_e$ to a vector $`w\in U^*`$. Its representative in the dual of $U_e$ is the orthogonal projection

```math
w-F\phi^t L_F^{-1}\phi w.
```

Here $`7w\in U`$, $`7 L_F^{-1}`$ is integral, and $`F\phi^t`$ maps $V$ into $U$. Multiplication by 49 therefore lands in $U_e$. The determinant valuation and the Gram rank modulo seven now give all the displayed factors.

## Canonical extension and the two extra forms

All lattices in this section are local at seven. For $`R=K_e,D_e,T_e`$ put $`\widehat R=R+7R^*`$.
By the table $`49R^*\subseteq R`$, so these are integral extensions of index $`7^{2a}`$.
In particular $`\widehat K_e`$ is unimodular.

We have $`7U_e^*\subseteq K_e^*`$ because $F$ is seven times the projector onto the chosen summand and maps $K_e$ into $U_e$. The class of a member of $`7U_e^*`$ in $`K_e^*/K_e`$ is killed by seven. Since this last group is a direct sum of cyclic groups of order 49, every such class is divisible by seven. Hence $`\widehat U_e\subseteq\widehat K_e`$.
Primitivity of $U_e$ in $K_e$ and equality of the indices now give

```math
\widehat U_e=\widehat K_e\cap (U_e\otimes\mathbb Q_7),\qquad
\widehat K_e=K_e+\widehat U_e=K_e+\widehat U'_e .
```

Using the opposite summand gives $`F\widehat K_e=FK_e`$.
Thus the class space $`\widehat U_e/FK_e`$ carries a nondegenerate ordinary dot product modulo seven, since $`FK_e=7\widehat U_e^*`$ by primitivity in the enlarged unimodular lattice.
The old space $`U_e/FK_e`$ is nondegenerate by the isomorphism with $`U/FK`$. We can write down its orthogonal complement.

On the direct sum of the even-cycle planes put $`R_F=L_F/7`$. For any vector $v$ there choose $`b_v\in FK`$ restricting to $`R_F v`$ on $Q$, possible by the restriction result. Define

```math
h_v=\frac{1}{7}F\phi^t v-b_v .
```

This is in the rational edge section. Its pairing with $`u\in U_e`$ is $`-b_v\cdot u`$, a multiple of seven because $`FK=7U^*`$. Thus $`h_v\in7U_e^*`$ and it is orthogonal to the old classes modulo seven. The choice of $b_v$ is immaterial modulo $FK_e$ by $`U_e\cap FK=FK_e`$.
Using $`F^2=7F`$, the definition of $b_v$ and $`b_v\cdot b_w\equiv0\pmod7`$ gives

```math
h_v\cdot h_w\equiv-v\cdot R_F w\pmod7 .
```

For half-length $m$ even use the two seed vectors of the pattern $`(u,v,-u,-v)`$ in cyclic order starting with a $\tau$-edge.
On these coordinates $\tau$ interchanges the seeds, $\pi=-\tau$, and the original dot product has matrix $mI$.
The displayed pairing has the following two matrices over $`\mathbb F_7`$, for the negative and positive eigenspaces respectively.

```math
-m\begin{pmatrix}3&1\\1&3\end{pmatrix},
\qquad
-m\begin{pmatrix}1&-2\\-2&1\end{pmatrix}.
```

Their determinants are nonzero squares. Since $-1$ is nonsquare both planes are anisotropic. Different cycles are orthogonal. The resulting $2a$ vectors exhaust the complement by the index of the extension.

## Arithmetic check

The [local matrix check](edge_forms.py) in this directory runs with `python3 edge_forms.py`. It constructs all eleven partitions, uses unit elimination modulo 343 on the compressed operators, and checks the two displayed plane forms modulo seven. It checks the operator calculations, taking the 27-column theorem as input.
