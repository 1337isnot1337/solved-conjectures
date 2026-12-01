# A nonnegative restriction for composite integer targets

Let $r\ge3$, $s=r+1$, $m=2s$, $w_i=u_i^{r+1}v_i^r$. For squarefree $q$, count only tuples whose coordinates are all units and whose monomial residues at **each** $p\mid q$ form a minimal zero sum. This means $\sum_i w_i=0$ modulo $p$ and every nonempty proper subsum is nonzero modulo $p$. Write $M_q$ for the indicator. Every counted tuple has $q\mid F$, where $F=\sum_i w_i$. In an integer region with $0<F<2q$, any point counted by $M_q$ gives precisely $F=q$, even when a proper subset sums to some prime divisor of $q$ at other candidate points.

For $p\nmid2r(r+1)$, consider a frequency with at least one nonzero coordinate in every row and both coordinates nonzero in at least one row. Then its unnormalized complete transform satisfies

```math
|\widehat M_p(\xi)|\ll_r p^{s-1/2}.
```

This bound holds for the nonnegative indicator itself. In particular it multiplies to $O_{r,\epsilon}(q^{s-1/2+\epsilon})$ if the row condition holds at each prime and $(q,2r(r+1))=1$. There is no further exception for repeated dual monomial values. For primes $p\ge s$ the zero frequency is positive and equals $p^{m-1}(1+O_r(1/p))$. Thus for products of such good primes the mean is at least $c_{r,\epsilon}q^{-1-\epsilon}$.

### The additional linear equations

Expand the conditions on proper subsums by inclusion-exclusion. Given a collection $\mathcal A$ of forbidden proper subsets, its intersection term imposes $F=0$ and all their subsums equal to zero. Impose the full sum with multiplier $t$ and each additional equation with its own multiplier $y_A$. All multipliers are independent and uniform on the entire prime field, even if some equations are dependent. For row $i$ write

```math
b_i(y)=\sum_{A\in\mathcal A,\ i\in A}y_A .
```

The intersection transform divided by $p^s$ equals the expectation of the product of the normalized row sums $B_i(t+b_i(y))/p$ from the [prime calculation](kloosterman-fibre.md). Every such factor is bounded uniformly in the multipliers. At a zero argument the torus sum is the product of two one-dimensional sums of additive characters, of magnitude at most $p-1$ under the frequency hypothesis. Thus omitting the finitely many poles in $t$ at a fixed $y$ costs $O_r(1/p)$. Except for an $O_r(1/p)$ fraction of $y$, any two nonidentical forms $b_i,b_j$ have different values. The omission of these exceptional $y$ costs the same.

Call a row active when both its frequencies are nonzero. At generic $y$, on the open multiplier line the active factors are normalized Kloosterman traces shifted by $b_i(y)$ and dilated by $W_i=H_i^{r+1}L_i^r$, up to the constant $1/p$. For the distinct pairs $(b_i(y),W_i)$ the connected geometric groups form a product. Indeed identical shifts with distinct dilations are covered by the [adjoint wild-character test](pairing-removal.md). Distinct shifts have different finite wild points: at its own pole the exterior-square representation has a nontrivial wild character, since some two distinct $2r$-th roots have nonzero sum, whereas the other adjoint representation is lisse there. This again rules out a graph identification of two simple Lie factors. The normalized inactive factors are bounded combinations of Kummer characters of the shifted multipliers. These are finite geometric twists. The argument applies outside finitely many primes depending on $r$; the uniform bound at the other good primes follows by increasing its constant.

Consequently the leading average over $t$ is the sum over perfect matchings of the active rows whose partners have both equal $W$ and equal shifts, times the average of the product of the inactive factors alone. If there is no matching the leading term is zero. This follows from the orthogonal invariant argument in [the cumulant calculation](connected-fibre.md), applied on the line with its finitely many poles removed. The finite twist may be a product of Kummer characters with different shifts. A geometrically constant such twist contributes its own mean up to $O_r(p^{-1/2})$; a geometrically nonconstant twist has both its mean and its tensor average $O_r(p^{-1/2})$. The number of punctures, ranks and conductors are bounded in terms of $r$. The same degree-one trace bound therefore gives $O_r(p^{-1/2})$ throughout. Restoring exceptional $y$ and the omitted multiplier values does not affect that error.

Averaging in $y$, the matching condition on shifts is simply that each $A\in\mathcal A$ contains either both partners or neither. For a given compatible matching the term left is the *unrestricted* average of the inactive product in $t,y$; replacing the generic average by this one costs $O_r(1/p)$.

### Why every leading term cancels

Fix a matching of all active rows with equal partner $W$. There is at least one pair $`I=\{i,j\}`$, and it is a proper subset since $s>2$. In the inclusion-exclusion sum toggle membership of $I$ in $\mathcal A$. Compatibility of the whole matching is preserved. The new multiplier for $I$ occurs in no inactive row, so its introduction does not change the unrestricted average remaining after the contractions. The two signs are opposite. Summing over matchings eliminates every leading term and leaves the stated square-root error. Chinese remaindering multiplies the local transforms with unit scalings of their frequencies, which preserve the row conditions. The factor $C_r^{\omega(q)}$ is $O_{r,\epsilon}(q^\epsilon)$.

For the mass, the map from a pair of units to its monomial value has exactly $p-1$ preimages per unit residue. Inside the linear hyperplane $F=0$ in the $s$ monomial variables, zeros in a coordinate or proper subsum each occupy at most $p^{s-2}$ points. The good monomial vectors consequently number $p^{s-1}+O_r(p^{s-2})$. The vector $(1,\ldots,1,-(s-1))$ certifies positivity whenever $p\ge s$. Multiplying by $(p-1)^s$ gives the asserted local count. A product of the resulting local factors is $\gg_{r,\epsilon}q^{-1-\epsilon}$ after division by $q^m$, using positivity for the finitely many small primes.

The Fourier bound applies without a polynomial exceptional locus to this smaller, genuinely nonnegative fibre. In particular its zero frequency gives a positive contribution at squarefree composite integer targets with all prime divisors at least $s$. Bounding the remaining incomplete sum in a positive box is still open.
