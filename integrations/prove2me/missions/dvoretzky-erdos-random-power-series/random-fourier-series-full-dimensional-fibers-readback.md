# G2 · `Prove2MeDvoretzkyErdosSeries.distinct_integer_frequencies`

Let $`\mathbb N=\{0,1,2,\ldots\}`$. For every pair of functions $a\colon\mathbb N\to\mathbb C$ and $f\colon\mathbb N\to\mathbb Z$, put
```math
E(k)=\sum_{j=0}^{k}|a(j)|^2.
```
Assume all four conditions below.

1. $f$ is injective. The integer frequencies may be negative, zero or positive and need not be increasing.
2. $a(k)\to 0$ in $\mathbb C$ as $k\to\infty$.
3. $E(k)\to+\infty$ as $k\to\infty$.
4. For every real $\varepsilon>0$ there exists $K\in\mathbb N$ such that for every $k\ge K$ with $|a(k)|\ne 0$,
   $E(k)\le\varepsilon\log(1/|a(k)|)$,
   where $\log$ is the natural logarithm.

The energy includes index $k$. Zero coefficients are allowed, with no logarithmic test at their indices. There is no monotonicity assumption on the moduli.

Give $`\{\mathrm{false},\mathrm{true}\}^{\mathbb N}`$ the product probability measure with independent coordinates, each assigning mass $1/2$ to each Boolean value. Let $s_k(\omega)=+1$ if $\omega(k)=\mathrm{true}$ and $s_k(\omega)=-1$ otherwise.

Then for almost every $\omega$, simultaneously for every $w\in\mathbb C$, every $z\in\mathbb C$ with $|z|=1$, and every real $r>0$, one has
```math
\dim_{\mathrm H}
\left\{u\in\mathbb C\ \middle|\ |u|=1,\quad |u-z|\lt r,\quad
\lim_{N\to\infty}\sum_{0\le k\lt N}s_k(\omega)\,a(k)\,u^{f(k)}=w
\right\}=1.
```
The dimension is Hausdorff dimension in the usual metric of $\mathbb C$. The ball is open. The powers are integer powers and the complex limit uses every initial sum in the given index order, with the empty sum at $N=0$. The exceptional null set may depend on the pair $(a,f)$.
