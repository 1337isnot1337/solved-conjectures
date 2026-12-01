# The primitive product family on polynomially many major arcs

Fix $r\ge2$, $s=r+1$, $d_0=2r+1$ and $Y=X^{1/d_0}$. Take independent nonnegative smooth weights, compactly supported on the positive real line, for each of the $2s$ variables after division by $Y$. Choose them positive on sufficiently wide fixed intervals that the real representation density $J(v)$ for $\sum_i u_i^{r+1}v_i^r$ is positive for $1\le v\le2$. Such intervals exist by scaling both coordinates in each summand by $v^{1/d_0}$ from a positive point with equal summands and total 1. The product of the weights is denoted by $w$.

For a target $X\le n\le2X$, let $D$ be the product of the primes $p$ with $p^{r+1}\mid n$. Use the exponential sum

```math
T_n(\alpha)=\sum_{\mathbf u,\mathbf v}
 w(\mathbf u/Y,\mathbf v/Y)\,
 1_{\gcd(u_1,\ldots,u_s,D)=1}\,
 e\left(\alpha\sum_i u_i^{r+1}v_i^r\right).
```

Its $`n`$th Fourier coefficient counts exactly the weighted representations with $\gcd(u_1,\ldots,u_s)=1$, since every common prime of the $u_i$ in an exact representation must belong to $D$.

Fix $0<\theta<(2+3/s)^{-1}$, put $Q=Y^\theta$, and let $\mathcal M$ be the disjoint arcs of radius $Q/X$ around all reduced fractions of denominator at most $Q$. Uniformly for integers $n\in[X,2X]$, for some $\delta=\delta(r,\theta)>0$,

```math
\int_{\mathcal M}T_n(\alpha)e(-n\alpha)\,d\alpha
 =Y J(n/X)\prod_p\sigma_p(n)+O_{r,\theta,w}(Y^{1-\delta}).
```

The [explicit primitive factors](mixed-products.md) have product bounded below by a positive constant. Thus the major-arc contribution is positive and grows at least linearly in $Y$ for **every** target, with both factors of each powerful summand varying at scale $Y$.

### Applying the gcd sieve before approximation

Choose $\rho$ with $3\theta/s<\rho<1-2\theta$, and put $K=Y^\rho$. Expand the indicator as a sum of $\mu(d)$ over $d\mid D$ dividing every $u_i$. Discard $d>K$ temporarily. The total length of the arcs is $O(Q^3/X)$. For each $d$ meeting the support, the number of tuples with all $d\mid u_i$ is $O_w(Y^{2s}/d^s)$; this bound also holds when $d>Y$ because the variables are positive and bounded by a fixed multiple of $Y$. The integrated discard is

```math
\ll_w Y Q^3 \tau(D)K^{-s}\ll Y^{1-\delta}
```

after taking a sufficiently small exponent in the divisor bound. Here $Y^{2s}/X=Y$.

For each retained $d$, substitute $u_i=d z_i$ and split all variables into classes modulo $q$. Their scaled lattice meshes are $qd/Y$ in the core coordinates and $q/Y$ in the other coordinates. The phase left after removing the rational central frequency has parameter $|\beta|X\le Q$. Because $K Q^2/Y$ is a negative power of $Y$, Poisson summation on these classes gives the zero-frequency integral with error negligible to any fixed power, uniformly under summation over the retained divisors, residue classes and arcs. Concretely, each derivative of fixed order $k$ of the smooth scaled amplitude costs $O_{w,k}((1+Q)^k)$; repeated integration by parts against the nonzero dual lattice frequencies of size at least $Y/(q d)$ gives the claim. Compact support in the positive orthant keeps all derivatives uniform, independently of $d$.

The real factor is $Y$ times the density integral truncated to $|t|\le Q$. It differs from $Y J(n/X)$ by $O_{w,A}(Y Q^{-A})$ to each fixed order, since the phase on each single positive summand has a nonvanishing derivative. The finite arithmetic factor is

```math
\sum_{d\mid D,\ d\le K}\frac{\mu(d)}{d^s}
 \sum_{q\le Q}\sum_{a\bmod q}^{*}e_q(-an)
 \left(q^{-2}\sum_{z,v\bmod q}e_q(a d^{r+1}z^{r+1}v^r)\right)^s .
```

Restoring $d>K$ here costs $O(Q^2\tau(D)K^{-s})$ before multiplication by $Y$, since the inner normalized sums have modulus at most one.

### Arithmetic tail with the target-dependent sieve

After restoring all divisors, apply CRT. At each $p\mid D$ one has Lebesgue mass $C_0=1-p^{-s}$ for the primitive core tuples, and the local coefficient at positive conductor $p^h$ is $c_{p^h}(n)C_h/C_0$ after this mass is extracted. At $p\nmid D$ use the unrestricted coefficient $c_{p^h}(n)B_h^s$. This factorization follows also directly by conditioning uniform $p$-adic pairs on core primitivity at the primes dividing $D$: imposing $p\mid u_i$ for all $i$ multiplies the mass by $p^{-s}$ and scales the monomial by $p^{r+1}$, just as in the divisor sum.

The primitive factors have a weighted absolute bound $O_\epsilon(n^\epsilon)$ for weight $q^\lambda$, where $0<\lambda<1/[r(r+1)]$, by the [prime-power estimate](mixed-products.md). For $p\nmid n$ the unrestricted positive-conductor terms consist only of $-p^{-s}$ at $h=1$. For $p\mid n$ outside $D$ we have $v_p(n)\le r$, hence $h\le r+1$ in every nonzero term. Throughout that range $B_h\le 2/p$ by the recurrence. Also $|c_{p^h}(n)|\le p^r$ there, including the possible $h=r+1$ boundary. The corresponding weighted Euler factor is at most $1+O_r(p^{-1+(r+1)\lambda})$. These bounds prove that the combined arithmetic tail beyond $Q$ is $O_{r,\lambda,\epsilon}(n^\epsilon Q^{-\lambda})$.

At $p\nmid D$ the unrestricted density equals the primitive density at this particular target: once the working modulus exceeds $p^{v_p(n)}$, a solution with every $p\mid u_i$ is impossible because $v_p(n)<r+1$. Thus the infinite product assembled by the sieve is exactly $\prod_p\sigma_p(n)$. The preceding tail and truncation estimates give the claimed power saving. The complementary Fourier coefficient may still cancel this contribution.

### Why an absolute bound cannot finish the balanced family

Consider an integer target with no prime $`(r+1)`$st power divisor, so the target-dependent sieve above has no primes to remove. For the unweighted sum $A(\alpha)=\sum_{1\le u,v\le Y}e(\alpha u^{r+1}v^r)$, its full squared integral equals the [exact collision count](squarefree-dual.md) $E(Y)\asymp_r Y^2$. On the major arcs its squared integral is at most $O(Y^4 Q^3/X)$ by their measure and the trivial supremum. This is $o(Y^2)$ for the stated mesh. Hölder therefore gives $\int_{\mathfrak m}|A(\alpha)|^s\gg_r Y^s$ on the complementary arcs. With identical smooth weights supported on a fixed positive patch in each pair, the same lower bound follows from the diagonal in the squared integral. The individual-target major term has size $Y$.

There is an exact modular version. For $p\asymp Y^{2r+1}$ prime, $p^{-1}\sum_{t\ne0}|A(t/p)|^2\ge E(Y)-Y^4/p\gg_r Y^2$, since every equal integer pair of values is also a modular collision. The absolute sum $p^{-1}\sum_{t\ne0}|A(t/p)|^s$ is therefore at least a constant times $Y^s$, whereas the zero-frequency term is of order $Y$. This obstruction applies at every degree under study and requires a signed estimate for the particular coefficient.
