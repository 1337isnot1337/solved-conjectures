# Signed cancellation in the Fourier transform of a prime-power fibre

Put $D=2r+1$, $s=r+1$, $m=2s$ and $F=\sum_i u_i^{r+1}v_i^r$. Fix $p\nmid 2r(r+1)Dn$. Restrict all $m$ coordinates to units. For $h\ge2$ and an integer frequency vector $\xi$ whose coordinates are not all divisible by $p$, write

```math
K_h(n;\xi)=\sum_{\substack{x\bmod p^h\ \mathrm{units}\\ F(x)=n\bmod p^h}}
            e_{p^h}(\xi\cdot x).
```

The word “units” applies to every coordinate. These are the complete Fourier coefficients that arise when restricting the variables on this fibre to intervals. The following vanishing and cancellation statements concern the **signed** transform.

1. If some coordinate of $\xi$ is zero modulo $p$, then $K_h(n;\xi)=0$.
2. Write the entries of each pair of dual coordinates as $H_i,L_i$. If they are all units, a necessary condition for a nonzero transform is that all $H_i^{r+1}L_i^r$ belong to the same coset of the $`(D-1)`$th powers modulo $p$. Uniformly,
   $|K_h(n;\xi)|\le D(D-1)^{s-1} p^{h(m-1)/2}$.
3. For any integer $t$ prime to $p$ one has the exact cancellation
   $\sum_{j=0}^{p-1}K_h(n;(t+j p^{h-1})\xi)=0$.

### Finding the stationary points

In each solution class modulo $p$, the fibre is a smooth chart with $m-1$ free coordinates. One coordinate is solved uniquely in its prescribed residue class by Hensel's lemma. Translating the free coordinates by multiples of $p^{h-1}$ kills the exponential sum unless the restricted phase is stationary modulo $p$. This means

```math
\xi=\lambda\nabla F(x)\pmod p
```

for some unit $\lambda$. All gradient entries are units by hypothesis, proving the first assertion. Write $w_i=u_i^{r+1}v_i^r$. The stationary equations give $u_i=\lambda(r+1)w_i/H_i$ and $v_i=\lambda r w_i/L_i$. Substitution gives

```math
w_i^{D-1}=\frac{H_i^{r+1} L_i^r}{(r+1)^{r+1}r^r\lambda^D}.
```

The ratios $w_i/w_1$ therefore give the coset test, with at most $(D-1)^{s-1}$ possible lists. Their sum after including $w_1/w_1=1$ is nonzero since $\sum w_i=n$ and $n$ is a unit. Each list determines $w_1$ and then at most $D$ values of $\lambda$, so there are at most $D(D-1)^{s-1}$ stationary points modulo $p$.

### Size of a stationary contribution

The Hessian of a single monomial $u^a v^b$, with $a=r+1,b=r$, has determinant $-ab(D-1)u^{2a-2}v^{2b-2}$. Thus the full block Hessian $B$ is invertible on the torus. Euler's identities give $Bx=(D-1)\nabla F$ and $x\cdot\nabla F=Dn$. Consequently $\nabla F^{\mathsf T} B^{-1}\nabla F=Dn/(D-1)$ is nonzero modulo $p$. The restriction of $B$ to the tangent hyperplane is nondegenerate: its orthogonal complement for this bilinear form is spanned by $B^{-1}\nabla F$, which is not tangent. At a stationary point the Hessian of the restricted linear phase is $-\lambda$ times this restriction in chart coordinates. It is invertible modulo $p$.

For completeness, let $d=m-1$ and denote the chart phase by $f$. Hensel's lemma gives one lift of each stationary point for the system $\nabla f=0$ through every power. If $h=2k$, split the chart variables modulo $p^k$ and sum their $p^k$-spaced translates. Linear orthogonality leaves only the stationary class modulo $p^k$ and its contribution has modulus $p^{kd}$. If $h=2k+1$, first split modulo $p^{k+1}$ and sum translates spaced by $p^{k+1}$. This forces stationarity modulo $p^k$ and contributes $p^{kd}$. The $p^d$ remaining classes above the stationary point modulo $p^k$ give a nonsingular quadratic Gauss sum over the prime field, of modulus $p^{d/2}$. Taylor expansion modulo $p^{2k+1}$ gives this quadratic term; the higher terms vanish as $k\ge1$. The implicit chart has integral power series on its residue ball, by the unit derivative, so these expansions are valid there. This gives the stated uniform bound.

### Cancellation along a dual ray

Summing over $j$ first restricts the primal sum to $\xi\cdot x=0\pmod p$. This is a union of full residue charts. For any stationary chart the same dot product equals $\lambda Dn\ne0\pmod p$, by Euler's identity. The restricted sum therefore has no stationary chart and vanishes. This cancellation uses whole progressions of dilates in the dual variables. A short box of positive primal variables imposes varying Fourier weights on those progressions. Controlling those weights and the incomplete progressions remains necessary for the target.
