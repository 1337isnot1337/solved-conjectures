# A positive major-arc contribution at each individual integer

This step concerns a single target $n$, with no averaging in $n$. Use the form $F(\mathbf x)=\sum c_i x_i^r$ in $s=r+1$ variables from the [uniform multiplicity theorem](uniform-count.md), with the four pure cubes when $r=3$. Set $P=n^{1/r}$ and $e(t)=\exp(2\pi i t)$. Choose nonnegative smooth weights $w_i$ compactly supported on the positive real line, each positive near $(s c_i)^{-1/r}$. Define

```math
S_i(\alpha)=\sum_{x\in\mathbb Z} w_i(x/P)e(\alpha c_i x^r),\qquad
I_i(t)=\int_{\mathbb R} w_i(u)e(t c_i u^r)\,du .
```

For a positive integer $W$ take the union $\mathcal M$ of the arcs on the circle of radius $L/n$ centered at **all** $a/W$, $0\le a<W$. Fix $0<\eta<1$. Uniformly for $W\le P^{1-\eta}$ and $1\le L\le P^{\eta/2}$, for any fixed $A>0$, the signed integral over these arcs is

```math
\int_{\mathcal M}e(-n\alpha)\prod_i S_i(\alpha)\,d\alpha
= P\,\frac{R_W(n)}{W^{s-1}}\bigl(J+O_{A,r}(L^{-A})\bigr)
  +O_{A,r,\eta}(P^{-A}),
\qquad
J=\int_{\mathbb R}e(-t)\prod_i I_i(t)\,dt>0 .
```

The constants may depend on the fixed weights. In particular the left side is real and at least a constant times $P$ for every sufficiently large $n$ and every allowed modulus when $L$ exceeds a sufficiently large fixed constant. One may take $W$ divisible by all denominators up to a small constant times $\log P$.

### Proof

The arcs are disjoint for large $P$. For $\alpha=a/W+t/n$ split each sum into classes $v$ modulo $W$. Inside a class the smooth amplitude after scaling is $g_t(u)=w_i(u)e(t c_i u^r)$. Its derivative of order $k$ has $L^1$ norm $O_{k,r}((1+|t|)^k)$. Poisson summation on the progression gives the main term $(P/W) I_i(t)$ and an error bounded by

```math
O_{k,r}\left(\frac{P}{W}
       \left(\frac{W(1+|t|)}P\right)^k\right)
```

for $k\ge2$, uniformly in its translate. Summing those errors over the $W$ classes and taking $k$ sufficiently large makes the total $O(P^{-D})$ for any prescribed $D$, since the ratio in parentheses is $O(P^{-\eta/2})$. Thus the main term for $S_i$ equals $P I_i(t) W^{-1}\sum_{v\bmod W}e(a c_i v^r/W)$. All product errors are negligible to any fixed power even after summing the arcs, since each original sum is $O_r(P)$.

Multiply the main terms, put $d\alpha=dt/n$, and use orthogonality in $a$. The complete-sum factor is exactly $R_W(n)/W^{s-1}$, and $P^s/n=P$. Each $I_i(t)$ decays faster than any power of $|t|$ by integration by parts, because the phase derivative is nonzero on the compact support. Fourier inversion identifies $J$ as the convolution at 1 of the densities obtained from $`w_i(u)\,du`$ under $u\mapsto c_i u^r$. Each of those densities is positive in a neighborhood of $1/s$, hence $J>0$. The [uniform lower bound](uniform-count.md) finishes the estimate. To include all small denominators, take the least common multiple up to $Y$, whose logarithm is $O(Y)$.

### The remaining cancellation

The integral over the full circle counts weighted positive solutions of $F(\mathbf x)=n$. If $n$ is an exception to Erdős #1107, this count is zero, so the complementary arcs have a signed integral at most $-c_r n^{1/r}$. This conclusion holds simultaneously for every permitted $W$. The unsigned size of the complement can be much larger. For instance, in degree three take equal weights in the four pure-cube sums and $L$ fixed. The mesh has measure $2WL/n$, so its contribution to the second moment of an individual sum is $O(WL/P)$ using the trivial supremum bound. Parseval gives a full second moment comparable to $P$, since positive cubes are distinct. Cauchy–Schwarz then gives

```math
\int_{\mathcal M^c}|S_1(\alpha)|^4\,d\alpha\gg P^2.
```

An upper bound $o(P)$ for this absolute integral is therefore impossible, even for this fixed-degree instance. A proof by these arcs needs information about the signed coefficient at frequency $n$, or extra averaging over genuinely different representations.
