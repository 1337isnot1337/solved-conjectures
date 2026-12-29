# Spectral structure at the constant-degree upper bound

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), suppose a sequence of paired graphs approaches the constant-degree upper bound at a singleton fraction $r\in[61/100,5/8]$. After a lower-order deletion, all cross edges are shared and all nonempty blocks between paired groups are full matchings. The centered cross matrix of the resulting signed quotient has a prescribed limiting two-point spectrum. These are necessary conditions on a sequence attaining the [unrestricted upper calculation](linear-codegree-stability.md).

## Equality and parity decomposition

Use $q=\sqrt n$, $p=1-r$, and let $v,w$ be the limiting degrees into the physical paired and singleton parts from a paired vertex, in units of $q$. Let $2\ell,u$ be the corresponding degrees from a singleton. Write $x=p/2$ for the limiting fraction of paired groups. At equality in the [constant-profile bound](linear-codegree-stability.md#constant-degree-profiles-as-an-upper-bound), the three moment deficits vanish and these are the candidate mean degrees. In fact the mean quadratic form there is strictly positive definite, the multiplier on the mixed deficit is positive, and the two same-side deficits retain strictly positive coefficients after the covariance loss is absorbed. The [linear covariance estimate](linear-codegree-stability.md#centering-and-grouping-the-vertices) and its Gram matrix proof make all four degree vectors concentrate around these constants in normalized mean square.

The [split-edge penalty](signed-quotient.md#the-penalty-for-split-cross-edges) then permits deleting all split cross edges at cost $o(n^{3/2})$. A matched pair has at most one common neighbor among the matched vertices. Otherwise two common neighbors, including a paired vertex, would form a forbidden quadrilateral with it. Delete an edge to each such common neighbor, costing $O(n)$ edges. The remaining blocks between pairs are matchings, possibly incomplete. The cleaned sequence still attains the same upper bound, so the same equality and concentration conclusions apply to it.

In the physical paired part, change to an orthonormal basis with one even and one odd vector for each pair. These are the normalized sum and difference of its two vertex vectors, with an arbitrary ordering inside each pair. Write the internal paired adjacency in this basis as

```math
 \begin{pmatrix}D&K\\ K^{\mathsf T}&S\end{pmatrix}.
```

In the same basis the cross adjacency has an even block $\sqrt2 C$ and a zero odd block. Here $C$ is the zero-one quotient cross matrix, and write $B$ for the singleton adjacency matrix.

Away from the diagonal and partner entries, the physical paired Gram matrix agrees with the all-one matrix up to an error of Frobenius norm $o(n)$, by the vanishing deficit. The diagonal is $(v+w)q$ and the partner entries are $wq$, up to the same error norm, by concentration. Thus its even block has constant part $2J$ and diagonal part $(v+2w)qI$, and its odd block has only diagonal part $vqI$. The weighted singleton Gram matrix and the mixed codegree matrix are also all-one matrices up to $o(n)$ Frobenius error, after including the singleton diagonal term $(u+\ell)qI$. In the mixed block, the physical all-one term compresses to $\sqrt2 J$ on the even part and zero on the odd part.

Center the even and singleton coordinates by projecting off their respective constants, leaving the odd coordinates alone. Scale all adjacency blocks by $q^{-1/2}$. Use hats for the resulting blocks. Write $F\simeq G$ if for every fixed $\epsilon>0$, the difference has only $o(n)$ singular values above $\epsilon$. This discards any error of Frobenius norm $o(\sqrt n)$ and any difference of bounded rank. Inserting centering projections inside products changes each expression by bounded rank. The all-one terms disappear. We obtain

```math
 \widehat D^2+\widehat K\widehat K^{\mathsf T}
       +2\widehat C\widehat C^{\mathsf T}\simeq(v+2w)I,
 \qquad
 \widehat S^2+\widehat K^{\mathsf T}\widehat K\simeq vI,
```

```math
 \widehat D\widehat K+\widehat K\widehat S\simeq0,
 \qquad \widehat B^2+\widehat C^{\mathsf T}\widehat C\simeq(u+\ell)I,
```

```math
 \widehat D\widehat C+\widehat C\widehat B\simeq0,
 \qquad \widehat K^{\mathsf T}\widehat C\simeq0.
```

The positive-semidefinite sums in the first, second, and fourth identities imply that every hatted matrix has bounded operator norm after subtracting a matrix of rank $o(n)$. For example, all but $o(n)$ eigenvalues of the first sum are bounded, so the same holds for each of its positive-semidefinite summands by the min–max principle. The relation $\simeq$ respects multiplication by such matrices. To see this, split a vanishing error into a part of norm at most $\epsilon$ and a part of rank $o(n)$ using singular-value truncation. For products, multiply the bounded pieces and charge every product involving a removed piece to rank $o(n)$. Then let $\epsilon$ decrease.

## Incomplete matchings vanish

Put $T=\widehat C\widehat C^{\mathsf T}$. The square of the normalized, centered internal paired matrix has even block $(v+2w)I-2T$, odd block $vI$, and zero off-diagonal block, up to $\simeq$. A matrix commutes with its own square. Comparing the even-to-odd blocks of this commutation gives $(wI-T)\widehat K\simeq0$. The last mixed identity also gives $T\widehat K\simeq0$. Since $w>0$, this proves $\widehat K\simeq0$.

The squared singular values of $\widehat K$ have bounded second moment over $O(n)$ modes. Indeed the odd compression of the uncentered $M^2/q$, where $M$ is the physical internal paired adjacency, differs from $vI$ by Frobenius norm $o(\sqrt n)$. This bounds the Frobenius norm of the smaller positive-semidefinite matrix $\widehat K^{\mathsf T}\widehat K$ by $O(\sqrt n)$. Thus truncation and Cauchy–Schwarz give $\lVert\widehat K\rVert_F^2=o(n)$. Centering in the even part discarded only $O(n)$ in the unscaled squared Frobenius norm. For this, the sum of absolute entries of a column of $K$ is bounded by the sum of the physical degrees of the two vertices in that group. The degree second moment bounds the sum of the squares of these column sums by $O(n^2)$, and projection onto the constant even vector divides this by the number of groups.

A block with one physical paired edge contributes two entries of magnitude $1/2$ to the uncentered $K$, accounting for the two ordered choices of its groups. Full matching blocks and empty blocks give zero. Hence the number of incomplete blocks is $2\lVert K\rVert_F^2=o(n^{3/2})$. Delete their edges. This leaves the full matchings and shared cross edges of the [signed quotient reduction](signed-quotient.md#quotient-criterion-for-full-matchings-and-shared-cross-edges).

## The two-point cross spectrum

The same block identities give

```math
 \widehat C\widehat C^{\mathsf T}\widehat C
   -\Lambda\widehat C\simeq0,
 \qquad \Lambda=v+2w-u-\ell.
```

For this, multiply the even Gram identity on the right by $\widehat C$, and the singleton Gram identity on the left by $\widehat C$. Subtract the results. The terms $\widehat D^2\widehat C$ and $\widehat C\widehat B^2$ agree up to $\simeq$ by the mixed identity, and $\widehat K\widehat K^{\mathsf T}\widehat C\simeq0$.

Let $\rho=w^2/r$. The saturated moment equations are $v^2+2w\ell=2x$, $u^2+w\ell=r$, $w(v+u)=r$, and $r\ell=xw$. They imply $\Lambda=w+\ell(1-\rho)$. To see this, multiply $v-u+w-(2-\rho)\ell$ by $v+u$. The resulting expression is $v^2-u^2+r-(2-\rho)x=v^2-2(1-\rho)x=0$. Here $\rho$ is in the bracket for the constant profile, so $\Lambda>w>0$.

By the singular-value decomposition, all but $o(n)$ squared singular values of $\widehat C$ lie within any fixed positive distance of $0$ or $\Lambda$. The squared singular values have a bounded second moment over the $xn+o(n)$ even coordinates: the cross quotient is quadrilateral-free, so $CC^{\mathsf T}$ has off-diagonal entries at most one and squared Frobenius norm $O(n^2)$. Centering cannot enlarge that bound. Centering also discards only $O(n)$ from the squared Frobenius norm of $C$, by the degree second moments on its two sides. Consequently the mean squared singular value of $\widehat C$ over the even coordinates tends to $w$, and no positive fraction of this mean can escape through $o(n)$ exceptional modes. The limiting empirical eigenvalue distribution of $\widehat C\widehat C^{\mathsf T}$ therefore has mass $w/\Lambda$ at $\Lambda$ and the remaining mass at zero.

This spectrum and the signed-quotient condition restrict a possible sequence attaining the constant-profile bound. The argument determines neither the existence of such a sequence nor the unrestricted coefficient for this chain. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).
