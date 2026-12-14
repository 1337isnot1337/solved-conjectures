# A spectral test for the exterior of a four-vertex path

[ProofAtlas 407](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-edge-reconstruction-conjecture)
· [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444)
· [Why all twelve path orders occur](README.md#the-signed-equation-on-paths)

The following equivalence concerns an arbitrary finite simple graph $X$
and four specified independent vertices $U$. Write $L$ for its
combinatorial Laplacian and $W$ for the three-dimensional space of
vectors supported on $U$ with coordinate sum zero. Use the ordinary
Euclidean inner product.

**Theorem.** The following are equivalent.

1. Adding the edges of any path through the four vertices in $U$, in
   any order, gives the same Laplacian characteristic polynomial.
2. For every real $z>0$, the quadratic form of $R=(zI+L)^{-1}$ on
   $W$ is a scalar multiple of squared norm.
3. For each distinct eigenvalue of $L$, its orthogonal spectral
   projection has scalar compression to $W$.

Compression means orthogonally projecting back to $W$ after the
operator acts. Invariance of $W$ under $L$ is unnecessary.

## Proof

Fix $z>0$. Write $b_{ij}=e_i-e_j$ for a difference of coordinate
vectors, and $r_{ij}=b_{ij}^{T}Rb_{ij}>0$ for distinct $i,j\in U$.
Orient path edges arbitrarily and collect the three differences as
columns of $B$. The determinant after adding that path, divided by
the original determinant, is
```math
 \frac{\det(zI+L+BB^T)}{\det(zI+L)}
   =\det(I+B^TRB).
```
Its expansion is one plus the sum of the three squared lengths,
the sum of the three two-column Gram determinants, and the
three-column Gram determinant. The last term is independent of the
path. Indeed every tree on these vertices gives an integral basis
of the lattice of zero-sum integer vectors on them. Any difference
is an integral sum along a tree path, so two such bases are related
by a matrix of determinant $\pm1$. The same argument on three
vertices makes the two-edge tree determinant on the triple omitting
$i$ independent of the tree. Call it $D_i$.

Fix a perfect matching on $U$ as the two end edges. For each choice
of a middle edge $ij$ crossing between the matched pairs, the
end-edge lengths and their joint determinant are fixed. The two
remaining two-edge determinants omit the two endpoints of the
whole path. Thus the only varying part is
```math
 r_{ij}-D_i-D_j.
```
Under condition 1 this is constant over the four choices. Any two
end matchings have two common choices for the middle edge, so the
constant $C$ works for all six pairs. Put $p_i=D_i+C/2$.
Then $r_{ij}=p_i+p_j$.

Let $i,j,k,l$ be distinct. The $R$ inner product of $b_{jk}$
and $b_{jl}$ is $(r_{jk}+r_{jl}-r_{kl})/2=p_j$. Hence
```math
 D_i=p_jp_k+p_jp_l+p_kp_l,\qquad
 D_i-D_j=(p_j-p_i)(p_k+p_l)=-(D_i-D_j)r_{kl}.
```
Since $1+r_{kl}>0$, all $D_i$ are equal. All six squared lengths
therefore agree. For the basis of differences from one fixed vertex,
the Gram matrix has this common value on the diagonal and half of
it off the diagonal. This is condition 2. Conversely condition 2
makes $B^TRB$ the same scalar multiple of $B^TB$ for each path.
Permuting vertices takes one path to another. The determinant ratios
agree for all positive $z$, giving condition 1 by polynomial identity.

Finally, if $P_\lambda$ denotes the orthogonal projection for the
eigenvalue $\lambda$, then
```math
 R=\sum_\lambda (z+\lambda)^{-1}P_\lambda .
```
Condition 3 implies condition 2 by summation. Conversely the
off-diagonal entries and the differences of diagonal entries of the
compression in an orthonormal basis vanish for every $z>0$ under
condition 2. These are rational identities. Multiply by $z+\lambda$
and evaluate after cancellation at $z=-\lambda$ to obtain condition 3.

## Consequences for an equal-deck pair

In the [four-path case](README.md), take $X$ to be the graph after
erasing the three path edges. The common minimum degree $d$ after
stripping isolates must be at least two. For $d=1$ all four vertices
would be isolated in $X$ and swapping two would contradict the sign rule.
Consequently the original edge count $m$ is at least the vertex count $n$.

The edge deck determines the Laplacian polynomial in this range.
Indeed, taking all oriented edge differences as columns of $B_0$,
expand $\det(zI+B_0B_0^T)$ by the same identity. The coefficient of
$z^{n-j}$ for $j\le n$ sums the ordinary Gram determinants over the
$j$-edge subsets. The $j=n$ determinants vanish because the columns
have coordinate sum zero. For smaller $j$ each subset is counted on
$m-j>0$ cards, and its Gram determinant is unaffected by relabelling
or reorientation. Thus the two types have the same polynomial.
Every path order is one of these types, giving condition 1.

A nonzero scalar compression of a projection to $W$ has rank three.
Consequently **every eigenvalue whose eigenspace contains a vector
nonconstant on the four vertices has multiplicity at least three**.
There must even be at least two distinct such eigenvalues.
Otherwise the single visible spectral projection is the identity
on $W$, since the others annihilate it and the projections sum to
the identity. All differences would be eigenvectors with that one
eigenvalue. Comparing their Laplacian coordinates outside $U$ forces
identical external neighbor sets, contradicting the odd-symmetry
obstruction.

For example, erasing the path cannot leave an exterior with simple
Laplacian spectrum. This is only a necessary condition on the path
case. The [mixed attachments](MIXED.md) and graphs without a second
layer edge do not require this configuration.

Written and self-checked on 14 December 2026 by OpenAI Codex for
Cinna Davis. No independent review or Lean verification. A bounded
search on path completions, edge reconstruction, spectra and effective
resistance did not establish priority.
