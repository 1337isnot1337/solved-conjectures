# Exact local Fourier coefficients when the powerful cores vary

Use $s=r+1$ summands of the form $u_i^{r+1}v_i^r$ with positive integer variables, and impose $\gcd(u_1,\ldots,u_s)=1$. A representation of $n$ by this restricted family would answer #1107 at $n$. When both variable lengths are of order $Y$, the target has size $Y^{2r+1}$ and the volume prediction for its representation count is of order $Y$. Thus allowing both factors to vary still leaves a growing predicted pointwise count. This note computes the arithmetic factors; it does not assume a global asymptotic.

### A positive prime-power recurrence

For a unit frequency $a$ modulo $p^h$ define

```math
B_h=p^{-2h}\sum_{u,v\bmod p^h} e_{p^h}(a u^{r+1}v^r),
\qquad B_j=1\quad(j\le0).
```

The invertible substitution $(u,v)\mapsto(tu,t^{-1}v)$ multiplies the monomial by $t$. Thus $B_h$ is independent of the unit frequency, even when $p$ divides $r(r+1)$. For all $h\ge1$ the following is exact:

```math
B_h=p^{-1} B_{h-r-1}+U_h,
\qquad U_h=(1-p^{-1})p^{-\lceil h/r\rceil}
                  1_{h\not\equiv1\pmod r}.
```

The first term counts $p\mid u$ with the normalized exponential weight. For unit $u$, set $z=uv$. The monomial becomes $u z^r$. Averaging over unit $u$ gives a Ramanujan sum. It is zero for $r v_p(z)<h-1$, equals $-1/(p-1)$ for $r v_p(z)=h-1$, and equals one for $r v_p(z)\ge h$. If $h\equiv1\pmod r$, the last two contributions cancel. Otherwise only the last contributes. Multiplying by the proportion of unit $u$ gives $U_h$ above.

In particular $B_1=B_{r+1}=1/p$. Without the gcd condition, the normalized contribution at denominator $p^{r+1}$ for $n=p^{r+1}$ is $\phi(p^{r+1})B_{r+1}^s=1-1/p$. A conductor tail $O_\epsilon(n^\epsilon Q^{-\lambda})$ with any fixed $\lambda>0$ fails for this unrestricted family by taking $Q=n/2$ and $\epsilon<\lambda$.

### Removing the imprimitive contribution

Let $C_0=1-p^{-s}$. For $h\ge1$ the normalized complete exponential sum in all $2s$ variables with at least one unit $u_i$ is

```math
C_h=B_h^s-(p^{-1}B_{h-r-1})^s .
```

These coefficients are nonnegative and vanish if $h\equiv1\pmod r$. They satisfy $C_h\ll_r p^{-h(1+1/[r(r+1)])}$ with an implied constant independent of $p,h$. Indeed the recurrence, or the bound
$B_h\le 2\Pr((r+1)v_p(u)+r v_p(v)\ge h-1)$ with the boundary term treated separately, gives $B_h\ll_r p^{-h/(r+1)}$. For clarity, iteration of the recurrence yields terms bounded by $p^{-j}p^{-(h-(r+1)j)/r}$ for $0\le j<h/(r+1)$ and a last term $p^{-\lceil h/(r+1)\rceil}$. Reading the sum backwards gives a geometric progression with ratio $p^{-1/r}$, uniformly bounded in $p$. Factoring the difference of $`s`$th powers gives $C_h\le s U_h B_h^{s-1}$, which proves the claim.

Write $`c_m(n)=\sum_{a\bmod m}^{*}e_m(an)`$. The primitive local density for a positive integer $n$ is

```math
\sigma_p(n)=C_0+\sum_{h=1}^{v_p(n)+1} c_{p^h}(n) C_h.
```

This follows by finite Fourier inversion modulo $p^k$, normalizing the primitive solution count by $p^{k(2s-1)}$ and then separating reduced denominators. Frequencies of higher conductor have zero Ramanujan sum. At $p\nmid n$ the density is exactly $1-p^{-s}$. Consequently the product of the densities is $\zeta(s)^{-1}$ times a **finite** product over primes dividing $n$. In its expansion in reduced denominators, after extracting $\zeta(s)^{-1}$, the multiplicative coefficient for $p^h$ is $c_{p^h}(n)C_h/C_0$. Every nonzero denominator divides $`n\,\mathop{\mathrm{rad}}(n)`$, and each positive valuation is at least two and is not 1 modulo $r$.

For fixed $0<\lambda<1/[r(r+1)]$, the absolute sum of these multiplicative coefficients over $q>Q$ is $O_{r,\lambda,\epsilon}(n^\epsilon Q^{-\lambda})$. Indeed $|c_{p^h}(n)|\le p^h$, so the weighted Euler factors at $p\mid n$ are $1+O_{r,\lambda}(p^{-(1/[r(r+1)]-\lambda)})$. The other factors equal one. This removes the large-conductor obstruction above.

### Uniform positivity

Modulo $p$, orthogonality and $B_1=1/p$ give $p^{2s-1}+p^{s-1} c_p(n)$ total solutions. The singular solutions are precisely those in which each pair has $u_i v_i=0$. Indeed at a unit pair at least one of the derivative coefficients $r,r+1$ is a unit. There are $(2p-1)^s$ singular solutions when $p\mid n$, and none otherwise. Every smooth solution is primitive in the $u_i$ and lifts with $p^{2s-1}$ choices at each successive level.

The proportion of smooth solutions normalized by $p^{2s-1}$ is therefore at least $1-O_r(p^{1-s})$. For every individual prime it is positive uniformly in the target: a unit pair can realize any nonzero residue, by taking $u=t$ and $v=t^{-1}$, and two unit pairs can cancel to give zero, including at 2. The product of these lower bounds is positive. Hence $\prod_p\sigma_p(n)\gg_r1$ for every positive integer $n$.

The unit action treats all additive unit frequencies equally and makes the primitive arithmetic factor explicit. Exploiting this on the complementary arcs requires estimates for incomplete sums in the two positive variables, where the substitution does not preserve their ranges.
