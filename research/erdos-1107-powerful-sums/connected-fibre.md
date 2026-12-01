# A uniform Fourier estimate on the prime target after removing proper subsums

Let $r\ge3$, $s=r+1$, $p\nmid 2r(r+1)$ be prime and $w_i=u_i^{r+1}v_i^r$. Write $F=\sum_i w_i$. There is a real weight $L$ on $\mathbb F_p^{2s}$ with unnormalized additive Fourier transform satisfying

```math
\widehat L(0)=0,\qquad \sup_{\xi}|\widehat L(\xi)|\ll_r p^{s-1/2}.
```

For any unit tuple for which **every proper nonempty subsum** of the $w_i$ is nonzero modulo $p$, one has, pointwise,

```math
L(x)=\frac{p}{p-1}1_{F=0}(x)+c_{s,p}+O_r(p^{-s/2}),
\qquad c_{s,p}=-\frac1{p-1}+O_r(p^{-2}).
```

In particular, this holds on an integer box where all the $w_i$ are in $((1-\eta)p/s,(1+\eta)p/s)$ for fixed $0<\eta<1/(s-1)$ and all the factors are positive and less than $p$. There $F=0\pmod p$ detects exactly the integer $F=p$. This construction treats frequencies having arbitrary patterns of zero coordinates, including the sparse patterns where the [pair subtraction](pairing-removal.md) by itself need not give a square-root bound.

### A combination of subsum indicators

On the unit torus put $U_I=(p1_{\sum_{i\in I} w_i=0}-1)/(p-1)$, and define

```math
C(x)=\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{I\in\pi} U_I(x).
```

The sum is over all set partitions of the $s$ rows. Extend $C$ by zero off the torus. If the proper subsums are nonzero, all factors from partitions with at least two blocks equal $-1/(p-1)$. The single-block term gives the stated formula for $C$ with zero error and the explicit constant

```math
c_{s,p}=\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!
                      \left(-\frac1{p-1}\right)^{|\pi|}.
```

For $t$ uniform in $\mathbb F_p^\times$, let $B_i(t)$ be the complete two-variable torus sum with phase $H_i u+L_i v+t u^{r+1}v^r$. Orthogonality gives $U_I=\mathbb E_t e_p(t\sum_{i\in I}w_i)$. The transform of $C$ is therefore the joint cumulant of the $s$ variables $B_i(t)$, with the convention $\mathrm{cum}(X_1,\ldots,X_s)=\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{I\in\pi}\mathbb E\prod_{i\in I}X_i$. This convention follows by taking the coefficient of $z_1\cdots z_s$ in $\log\mathbb E\exp(\sum z_i X_i)$.

### At least one row with both frequencies nonzero

Call such a row active. For each distinct $W_i=H_i^{r+1}L_i^r$ from the active rows, take an independent real standard Gaussian $Z_{W_i}$, using the same one for repeated $W_i$. Take them independent of the uniform variable $t$. In the model for $B_i(t)/p$, replace every active row by $Z_{W_i}$ and keep all inactive rows equal to $B_i(t)/p$. For every subset of the rows, its joint product moment changes under this replacement by $O_r(p^{-1/2})$.

Indeed an inactive row is a bounded linear combination of multiplicative characters of $t$ with bounded coefficients, including the constant case. This is the [two-variable Gauss sum calculation](kloosterman-fibre.md). For active rows the $1/p$ constant in the normalized trace can be dropped at cost $O_r(p^{-1})$. For a product of active traces and one of the resulting characters, the connected monodromy invariants are exactly the pair contractions within equal $W$ groups. The [orthogonal group calculation](pairing-removal.md) applies to any subset since the tensor degree is at most $s<2r$. The arithmetic group fixes each contraction. Twisting by a nontrivial Kummer character eliminates its contribution in degree two, since the geometric character is nontrivial on the full fundamental group and trivial on the connected component. More explicitly, the invariant candidates before twisting by that finite character are contained in the connected monodromy invariants, all of which carry the trivial action. The degree-one trace is $O_r(\sqrt p)$ uniformly by the same conductor bound. The resulting average is the number of matchings times the mean of the character, up to $O_r(p^{-1/2})$. Wick's formula identifies that matching count with the Gaussian moment. The finitely many exceptional primes in the monodromy argument can be included by enlarging the constant.

All moments occurring here are bounded in terms of $r$. The error in their cumulant polynomial is thus $O_r(p^{-1/2})$. The model cumulant vanishes if there are both active and inactive rows, by independence of the two groups. If all rows are active, their joint Gaussian logarithmic moment generating function is quadratic and $s>2$. Consequently $|\widehat C(\xi)|\ll_r p^{s-1/2}$ whenever at least one row is active.

### Removing the remaining frequencies in physical space

Let $E_{u_i}$ denote averaging in that coordinate over the entire prime field, and likewise for $v_i$. Define the projection and weight

```math
P=\prod_{i=1}^s(E_{u_i}+E_{v_i}-E_{u_i}E_{v_i}),\qquad L=C-PC .
```

The multiplier of $P$ is precisely the indicator that every row has a zero frequency in at least one coordinate. The preceding estimate therefore gives the claimed uniform Fourier bound and the exact zero mean.

It remains essential to bound the effect on actual positive tuples. Expand each term of $C$ using one independent nonzero additive multiplier for each partition block. Before averaging over the multipliers the expression factors over the rows, each with its unit indicator. For fixed nonzero $t$ and fixed unit $v$, the average in $u$ of $1_{u v\ne0}e_p(tu^{r+1}v^r)$ has modulus $O_r(p^{-1/2})$ by the one-variable Gauss-sum expansion over the characters of order dividing $r+1$. For $v=0$ it vanishes. The corresponding $v$ average obeys the same bound using $r$, and averaging in both coordinates preserves the bound. Each expanded term of $P$ averages at least one coordinate in every row. Hence $`\|PC\|_\infty\ll_r p^{-s/2}`$. This proves the pointwise comparison.

In a positive box as above, with any nonnegative mass $V$ counted with multiplicity, the centered representation count can now be tested against a single function flat at all Fourier frequencies. The cost of discarding $PC$ is $O_r(Vp^{-s/2})$, smaller than the expected order $V/p$. An estimate for the *signed* Fourier sum against the particular positive box is still required.
