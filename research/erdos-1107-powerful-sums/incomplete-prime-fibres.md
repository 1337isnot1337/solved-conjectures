# Incomplete product sums at prime denominators

Fix $r\ge3$ and $s=r+1$. For a prime $p$ and $1\le H<p$ count the tuples $1\le u_i,v_i\le H$ with $\gcd(u_1,\ldots,u_s)=1$ and

```math
\sum_{i=1}^s u_i^{r+1}v_i^r\equiv a\pmod p .
```

Write $N_p(a,H)$ for this count and $M(H)$ for the number of such primitive tuples before imposing the congruence. Set $\kappa=2^{1-r}$ and $D=p^{-1}+H^{-1}+p/H^r$. Then uniformly in $a$,

```math
\left|N_p(a,H)-\frac{M(H)}p\right|
 \ll_{r,\epsilon}H^{2s-2+\epsilon}(\log(2p))^2
          \min(1,D^{\kappa(s-2)}).
```

Here $M(H)=H^{2s}/\zeta(s)+O_r(H^{2s-1})$. In particular, for any fixed $\eta>0$ the relative error tends to zero with a power saving in $p$ throughout $p^{\gamma_r+\eta}\le H<p$, where

```math
\gamma_3=3/7,\qquad
\gamma_r=\frac{1}{2+(r-1)2^{1-r}}\quad(r\ge4).
```

Every exponent here is strictly below $1/2$. Both factors of every summand are restricted before their residues are taken. The bound applies even at $a=0$.

### The centered second moment

For $1\le U,V\le H$ let

```math
A(t)=\sum_{u\le U}\sum_{v\le V} e_p(t u^{r+1}v^r),\qquad
X_J(\chi)=\sum_{1\le j\le J}\chi(j).
```

All variables are positive. The multiplicative energy $E$, counting equal product residues for two pairs, is

```math
E=\frac1{p-1}\sum_{\chi\bmod p}
 |X_U(\chi^{r+1})|^2 |X_V(\chi^r)|^2.
```

The principal character contributes $(UV)^2/(p-1)$. For characters whose two powers are both nonprincipal, apply Cauchy–Schwarz and the Ayyad–Cochrane–Zheng fourth-moment bound $(p-1)^{-1}\sum_{\psi\ne1}|X_J(\psi)|^4\ll J^2\log^2(2p)$. The power maps have fibers of size at most $r+1$ and $r$, respectively, so the contribution is $O_r(UV\log^2(2p))$. For each nonprincipal exceptional character, exactly one of its two powers is principal. There are $O_r(1)$ such characters; Pólya–Vinogradov bounds the nonprincipal interval sum by $O(\sqrt p\log(2p))$. These terms together cost $O_r(H^2\log^2(2p))$. [Ayyad–Cochrane–Zheng, fourth character moment](https://www.sciencedirect.com/science/article/pii/S0022314X96901055)

By additive Parseval, $p^{-1}\sum_{t\ne0}|A(t)|^2=E-(UV)^2/p$. The difference of the two principal terms is $(UV)^2/(p(p-1))\ll H^2$. Therefore the centered second moment is $O_r(H^2\log^2(2p))$ even when one interval is much shorter than the other.

### Higher moments and the gcd restriction

Use $V=H$. At every nonzero $t$, fix $u$ and apply classical Weyl differencing to the $v$ sum. The denominator of $t u^{r+1}/p$ in lowest terms is exactly $p$. This gives

```math
|A(t)|\ll_{r,\epsilon}
 U H^{1+\epsilon}\min(1,D^\kappa).
```

Insert the identity $1_{\gcd(\mathbf u)=1}=\sum_{d\mid u_i\ (\forall i)}\mu(d)$. After substituting $u_i=d z_i$, the new interval has $U=\lfloor H/d\rfloor$ and the nonzero frequency is multiplied by $d^{r+1}$, a unit modulo $p$. The zero frequency contributes exactly $M(H)/p$, where $M(H)=H^s\sum_{d\le H}\mu(d)\lfloor H/d\rfloor^s$. Expanding the floors and bounding the convergent tail gives its stated asymptotic.

For each $d$, bound $s-2$ factors by the supremum and integrate the last two using the centered second moment. Summing the errors over $d$ costs the convergent sum $\sum d^{-(s-2)}$, since $s\ge4$. Absorb the fixed multiple of $\epsilon$ into a fresh $\epsilon$. This proves the uniform estimate.

To obtain the displayed exponents, write $H=p^b$. For $r=3$ and $3/7<b\le1/2$, the power saving criterion is $2b+(3b-1)/2>1$. For $r\ge4$ the stated threshold already exceeds $1/(r-1)$, so the criterion is $b(2+(r-1)\kappa)>1$. Larger $H$ only improves the relative error.

### What this gives for exact targets

For $p\asymp H^{2r+1}$ the individual sums have size comparable to the modulus, so a congruence count in a suitably restricted real range could detect an individual integer. The proved range only reaches $p\le H^{1/(\gamma_r+\eta)}$. Orthogonality here uses cancellation inside an incomplete product sum, but it does not reach the modulus needed for that last step.
