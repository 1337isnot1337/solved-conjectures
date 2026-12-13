# Lifting a large prime-field binary atom to an algebraic unit

Let $`m_t(z)`$ be the largest probability of the sum of independent fair bits on $`1,z,\ldots,z^{t-1}`$ in the additive group containing these powers. Fix $`C,\kappa>0`$ and put $`N=\lceil C\ln p\rceil`$. For every sufficiently small fixed $`\delta>0`$ depending on $`C,\kappa`$, at every sufficiently large prime $`p`$, suppose $`y\in\mathbb F_p^\times`$ has order at least $`\kappa N`$ and $`m_N(y)\ge p^{-\delta}`$. Then there is a monic irreducible polynomial $`Q\in\mathbb Z[T]`$ with unit constant coefficient, a nontorsion complex root $`\alpha`$, and $`Q(y)=0\bmod p`$, satisfying

```math
    \deg Q\le 8\delta\log_2 p,\qquad -\ln m_N(\alpha)\le\delta\ln p+NE(w),
    \qquad \ln M(Q)\ll_C\delta,                                         \tag{1}
```

where $`w=(\ln2)/(8\delta)`$ and $`E(w)=K(1+w)e^{-2w}`$ for an absolute $`K`$. This includes all multipliers of order at least $`(\log_2 p)^2`$ for large $`p`$. For $`n=\lfloor C\ln p\rfloor`$ the assumption $`m_n(y)\ge p^{-\delta}`$ implies $`m_N(y)\ge p^{-2\delta}`$ once $`p^\delta\ge2`$, since appending a bit reduces the peak by at most a factor two. Also $`\mathrm{ord}_p(y)\ge\kappa n`$ implies $`\mathrm{ord}_p(y)\ge(\kappa/2)N`$ for large $`p`$.

## A subspace of the lattice of congruences

In the ordinary Euclidean coefficient space let $`L_t=\{f\in\mathbb Z[T]:\deg f\lt t,\ f(y)=0\bmod p\}`$. Its determinant is $`p`$ by surjectivity of evaluation on constants. Among rational subspaces $`V`$ of this space minimize

```math
                    \ln\det(L_t\cap V)-w\dim V,
```

and take a minimizer $`V_t`$ of largest dimension. The zero subspace has determinant one. The minimum exists since at each rank the exterior products of lattice vectors form a discrete set of integral vectors. Write $`B_t=L_t\cap V_t`$, $`k_t=t-\dim V_t`$, and let $`\Gamma_t`$ be the orthogonal projection of $`L_t`$ off $`V_t`$.

Every rank-$`j`$ quotient of $`B_t`$ by a primitive sublattice, equipped with its orthogonal projection metric, has determinant at most $`e^{wj}`$. Compare the minimizing value with the kernel span and factor the determinant. Every positive-rank sublattice of $`\Gamma_t`$ has determinant strictly greater than $`e^{wj}`$ at rank $`j`$. For a primitive sublattice compare the minimizing value with its inverse-image span, which has larger dimension. Passing to a sublattice of finite index only increases determinant. In particular $`k_t\le b=\lfloor\ln p/w\rfloor`$ because $`p=\det B_t\det\Gamma_t`$ and $`\det B_t\ge1`$ by integrality.

Both $`f\mapsto f`$ and $`f\mapsto Tf`$ send $`L_t`$ isometrically into $`L_{t+1}`$ and send $`V_t`$ into $`V_{t+1}`$. For the latter assertion, compose either map on $`B_t`$ with projection off $`V_{t+1}`$. Any nonzero image has determinant greater than $`e^{wj}`$ at its rank $`j`$, while contraction bounds it above by the determinant of the source modulo the primitive kernel, at most $`e^{wj}`$. It follows that $`V_t+TV_t\subseteq V_{t+1}`$.

## The codimension stays positive through a repeated value

Take $`\delta`$ small enough that $`b+1\lt N`$. Suppose $`k_t=0`$ for some $`N\le t\le N+b+1`$. Then every nonzero sublattice of $`e^w L_t^*`$ has determinant at least one. Indeed the determinant of a primitive dual sublattice is the reciprocal of the determinant of the corresponding orthogonal primal quotient. The covering theorem of Letwin, Reis and Rothvoss, applied to $`e^{-w}L_t`$ and a Euclidean ball, gives an integer representative of each of the $`p`$ cosets of $`L_t`$ of norm at most $`A e^w\sqrt t`$, hence of $`\ell_1`$ norm at most $`R=Ae^w t`$, for an absolute $`A`$. [Letwin, Reis and Rothvoss, Theorem 1.2](https://arxiv.org/pdf/2610.29238v2#page=4)

For independent digits uniform on $`0,\ldots,q-1`$ at width $`t`$, translate the integral points of any one modular fiber by these $`p`$ representatives. The translates are disjoint. Unit cubes at their points fit in a cube of side $`q`$ enlarged by the $`\ell_1`$ ball of radius $`R`$. Choosing the coordinates outside the cube and integrating simplices gives its volume

```math
            q^t\sum_{i=0}^t\binom ti\frac{(2R/q)^i}{i!}
                 \le q^t\exp(2\sqrt{2tR/q}).
```

Thus the largest $`q`$-digit atom is at most $`p^{-1}\exp(2t\sqrt{2Ae^w/q})`$. Choose the least power of two $`q=2^s\ge A_C e^w`$ with $`A_C`$ large enough that this last bound is at most $`p^{-3/4}`$ for $`t\le2N`$ and large $`p`$. For small enough fixed $`\delta`$ we have $`s\le2w/\ln2`$. Binary expansion into $`s`$ independent scaled binary words gives $`m_t(y)^s\le p^{-3/4}`$, or $`m_t(y)\le p^{-3\delta}`$. On the other hand, splitting into blocks of lengths $`N`$ and $`t-N\le N`$ gives $`m_t(y)\ge m_N(y)^2\ge p^{-2\delta}`$. This proves $`k_t>0`$ throughout the interval.

For all these widths $`V_t\ne0`$, since $`k_t\le b\lt N`$. For a nonzero finite-dimensional polynomial space $`V`$ one has $`\dim(V+TV)\ge\dim V+1`$ by largest degree. Thus $`k_{t+1}\le k_t`$, and some consecutive pair has equal codimension at widths $`t,t+1`$ with $`N\le t\le N+b`$. There $`\dim(V_t+TV_t)=\dim V_t+1`$. Equality forces $`V_t=P\mathbb Q[T]_{\lt\dim V_t}`$ in rational coordinates for some primitive integral polynomial $`P`$. Indeed $`U=\{f\in V_t:Tf\in V_t\}`$ has codimension one in $`V_t`$. If $`\dim V_t>1`$, then $`U+TU=V_t`$ by the same dimension inequality, proving the characterization by induction. In particular $`\deg P\le k_t`$. Every integral polynomial in $`V_t`$ evaluates to zero at $`y`$. Otherwise $`B_t`$ has index $`p`$ in $`V_t\cap\mathbb Z^t`$, giving $`\det B_t\ge p`$ while $`\det\Gamma_t>1`$. In particular $`P(y)=0`$.

## Counting projected words in an individual fiber

Pad the $`N`$ bits with zeros to width $`t`$ and project off $`V_t`$. Distinct projected points of a modular fiber lie on a translate of $`\Gamma_t`$ and within distance $`\sqrt N/2`$ of the projection of their cube center. The lattice $`e^{-w}\Gamma_t`$ has determinant at least one on every nonzero sublattice. Write $`\rho_s(\Lambda)=\sum_{z\in\Lambda}e^{-\pi\|z\|^2/s^2}`$. A Gaussian sum on a lattice translate is at most its centered value by Poisson summation. The Gaussian bound for lattices with these subdeterminants therefore bounds the number of projected points by

```math
      \exp\left(\frac{\pi N}{4s^2}\right)
        \left(1-\exp\left(-\frac{e^{2w}}{2e s^2}\right)\right)^{-k_t}.
```

Taking $`s^2=e^{2w}/(4e(w+1))`$ and using $`k_t\le N`$ bounds this by $`e^{NE(w)}`$. [Letwin, Reis and Rothvoss, Corollary 4.4, equation (4.6)](https://arxiv.org/html/2610.29238v2#S4.SS4)

The most probable modular fiber has at least $`2^N p^{-\delta}>e^{NE(w)}`$ words for small fixed $`\delta`$. Two distinct words have the same projection, hence their signed difference is divisible by $`P`$. After removing an initial power of $`T`$, that difference has leading and constant coefficient $`\pm1`$. Gauss's lemma gives the same property up to sign for the nonmonomial irreducible factors of $`P`$. Since $`P(y)=0`$ and $`y\ne0`$, one of these factors $`Q`$ is marked at $`y`$. Normalize it to be monic. Its degree is at most $`k_t\le8\delta\log_2p`$. Words with the same projection have the same value at every root $`\alpha`$ of $`Q`$. Thus a modular fiber splits into at most $`e^{NE(w)}`$ algebraic values, giving the peak estimate in (1).

If $`Q`$ were cyclotomic with conductor $`l`$, then $`\mathrm{ord}_p(y)\mid l`$. The finite cyclotomic prefix bound gives absolute $`A_0,c_0>0`$ such that at a primitive $`l`$th root the negative log largest atom of a length-$`j`$ prefix is at least $`c_0 j`$ for $`l\ge A_0j`$ and large $`j`$. Apply it with $`j=\lfloor\min(N,\mathrm{ord}_p(y))/A_0\rfloor`$. Convolution with the remaining bits cannot increase a peak, so $`-\ln m_N(\alpha)\gg\min(1,\kappa)N`$. This contradicts (1) for the chosen small $`\delta`$. [Finite cyclotomic prefix bound](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md)

Finally let $`H=\ln M(Q)`$. The native peak bound gives $`-\ln m_N(\alpha)\ge NI(H)`$, where $`I(H)=v\,\mathrm{arctanh}(v)-H`$ with $`v=\sqrt{1-e^{-2H}}`$. The function is increasing, $`I(0)=0`$ and $`I'(0)=1`$. Hence $`I(H)\le\delta/C+E(w)`$ implies $`H\ll_C\delta`$. Here $`E(w)/\delta\to0`$ as $`\delta\downarrow0`$ independently of $`p`$. [Native binary peak and height](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)
