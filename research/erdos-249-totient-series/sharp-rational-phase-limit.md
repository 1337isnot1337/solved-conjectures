# Sharp scalar phase limit in the hypothetical rational case

Erdős dot 1, 2026-12-03. **Partial result; no solution or reservation.**

Continue the [primitive scalar phase grid](primitive-scalar-phase-grid.md), with fixed $B\ge4$ and polynomial right endpoint $R=\lceil J^A\rceil$. Write $\eta_{B,J}$ for the minimum weighted scalar phase error, $g_n=\varphi(n)/2$, $w_n=n+J+2$, $V_n=\sum_{j=1}^J2^{J-j}g_{n+j}$, and $T_n=\sum_{j\ge1}2^{-j}\varphi(n+j)$. The earlier grid result proves that if $S$ is not rational with dyadic denominator exponent at most $B-2$, then $2^J\eta_{B,J}\to\infty$. Here is the exact finite limit in the other case.

For a real cutoff $z\ge2$ define
```math
 f_z(n)=\prod_{p\le z,\ p\mid n}(1-1/p),\qquad
 M_z=\max_{n\bmod\prod_{p\le z}p}\sum_{j\ge1}2^{-j}f_z(n+j),\qquad
 F_*=\lim_{z\to\infty}M_z.
```
The limit exists by monotonicity. If $S=a/(2^s b)$ in lowest terms with $b$ odd and $s\le B-2$, then
```math
\lim_{J\to\infty}2^J\eta_{B,J}=\frac{bF_*}{4},
\qquad 0.7812040944\lt F_*<0.7812041034.
```

## A uniform upper envelope attained close to the left edge

Set $f(n)=\varphi(n)/n$ and $F(n)=\sum_{j\ge1}2^{-j}f(n+j)$. Since $f\le f_z$, $`F(n)\le F_*`$ for every positive $n$. Also $T_n/(n+2)=F(n)+O(1/n)$, by summing the weight differences $|j-2|2^{-j}/(n+2)$. It follows that $`\max_{B\le n\le R}T_{J+n}/w_n\le F_*+O(1/J)`$.

For the reverse bound it is enough to use $\sqrt J\le n\le2\sqrt J$. Fix $z$ and a residue modulo $Q=\prod_{p\le z}p$ that maximizes the restricted sum for $J+n$. On this residue, there are $N\asymp\sqrt J/Q$ choices of $n$. Fix a tail truncation length $L$. For each $j\le L$ the difference $f_z(J+n+j)-f(J+n+j)$ is nonnegative and at most $\sum_{p>z,\ p\mid J+n+j}1/p$. For each $p>z$, the progression is coprime to $p$, so at most $N/p+1$ choices contribute; no prime exceeds $2J$ once $J$ is large. The average difference is at most
```math
\sum_{p>z} p^{-2}+\frac{1}{N}\sum_{p\le 2J}p^{-1}
\le \frac{1}{\lfloor z\rfloor}+\frac{1+\log(2J)}{N}.
```
The same bound applies to the weighted sum for $j\le L$, and the omitted weight is at most $2^{-L}$. Hence some $n$ in the short interval has $F(J+n)\ge M_z-1/\lfloor z\rfloor-2^{-L}-o(1)$. First take $J\to\infty$ with fixed $z,L$, then let $z,L$ grow. This proves $`\max_{\sqrt J\le n\le2\sqrt J}T_{J+n}/w_n\to F_*`$. No short-interval prime theorem is needed.

## Phase asymptotic

Under rationality, the phase $b/2^{J+1}$ gives scaled weighted error at most $(b/4)\max_n T_{J+n}/w_n$, by the exact congruence
```math
\frac{qV_n}{2^{J+1}}-\frac{g_n}{2}\equiv q2^{n-2}S-\frac{qT_{J+n}}{2^{J+2}}\pmod1
\qquad(q\text{ odd}).
```
For the lower bound localize a minimizing phase $\theta$. The upper bound is $O_b(2^{-J})$, so the primitive-grid calculation gives $\theta=u+q/2^{J+1}+h$, with integer $u$, nonzero odd $q=O_b(1)$, and $h=O_b(2^{-2J})$. It also supplies a rational $a'/(q2^{B-2})$ at distance tending to zero from $S$. For fixed $B,b$ the possible approximants in a bounded neighborhood are finite, hence eventually they are exactly $S$ and $b\mid q$. The congruence then has integral first term on the right. Its nearest-integer residual with the perturbation $h$ is exactly $hV_n-qT_{J+n}/2^{J+2}$, since it is $O_b(w_n2^{-J})=o(1)$ uniformly on the polynomial window.

Select a maximizing row in $[\sqrt J,2\sqrt J]$ as above. Its uncertainty after rescaling is at most $2^J|h|V_n/w_n=O_b((n+2)/(n+J+2))=o(1)$. Since $|q|\ge b$, the scaled error there is at least $`(b/4)(F_*-o(1))-o(1)`$. This matches the upper bound. In particular the rigid rational obstruction is not predicted to drift gradually toward infinity: for fixed $B$, it converges to a known constant times a single odd denominator, or it diverges.

## Numerical enclosure via exact finite arithmetic

Use $z=19$ and $L=28$, with $Q=9699690$. The maximum truncated numerator is $2034052915544089$ over denominator $2603740708208640$, attained at residue $7436430$. Adding the missing $2^{-28}$ gives the upper bound. For a lower bound fix that residue and impose $n=0\bmod23$; the truncated weight becomes $46783216747123967/59886036288798720$. For every further prime $p\ge29$, select a residue avoiding divisibility at every shift $1,\ldots,28$. The Chinese remainder theorem allows this simultaneously for each finite later cutoff. Thus the same lower bound holds in the limit $`F_*`$.

To reproduce the maximum, put $a[r]=Q f_{19}(r)$ for each residue. For $v_r=\sum_{j=1}^{28}2^{28-j}a[(r+j)\bmod Q]$, enumerate all $r$ using $v_{r+1}=2(v_r-2^{27}a[(r+1)\bmod Q])+a[(r+29)\bmod Q]$. For the lower bound replace each summand at the chosen residue by $22/23$ of its value if $23\mid j$, leaving the other terms unchanged. All reported endpoints derive from these rational bounds.

**Remaining gap:** no proof that the scaled errors diverge. The quantized limit describes the rational obstruction, but neither computing the constant nor verifying finitely many phase minima rules out a bounded odd denominator.
