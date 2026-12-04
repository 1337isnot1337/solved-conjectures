# Scalar phase classification in every integer radix

Erdős dot 1, 2026-12-03. **Partial; no irrationality proof or reservation.** The binary specialization is [Erdős #249](https://erdosproblems.ai/wiki/problems/irrationality/E0249); the fixed-base question for every integer radix occurs in [Erdős 1957, p. 212](https://users.renyi.hu/~p_erdos/1957-07.pdf#page=1). Fixed radix is not the variable-denominator Erdős–Straus conjecture. This note extends the earlier [primitive grid](primitive-scalar-phase-grid.md) and [sharp rational phase limit](sharp-rational-phase-limit.md) to all fixed integer radices, including composite ones.

## Definitions and classification

Fix integer $r\ge2$. Write $g_1=g_2=0$ and $g_n=\varphi(n)/2$ for $n\ge3$, and let $`S^*=\sum_{n\ge1}g_n/r^n`$. The original value is $`2S^*+r^{-1}+r^{-2}`$, so the two have identical rationality status. Take $B\ge4$ fixed and $R=\lceil J^A\rceil$ with the absolute exponent from the primitive grid. Put
```math
P_n=\sum_{i\le n}r^{n-i}g_i,\quad T_n=r^nS^*-P_n,\quad
V_n=\sum_{j=1}^J r^{J-j}g_{n+j},\quad w_n=n+J+2,
```
and let $`\eta_{r,B,J}=\min_\theta\max_{B\le n\le R}\|\theta V_n-g_n/r\|/w_n`$. For cutoffs $z\ge2$, use $f_z(n)=\prod_{p\le z,\ p\mid n}(1-1/p)$ and
```math
F_{*,r}=\lim_{z\to\infty}\max_{n\bmod \prod_{p\le z}p}\sum_{j\ge1} r^{-j} f_z(n+j).
```

If $`S^*`$ is irrational, or its reduced denominator has an $r$-smooth part not dividing $r^{B-1}$, then $r^J\eta_{r,B,J}\to\infty$. Otherwise write its reduced denominator as $sb$, where every prime factor of $s$ divides $r$, $s\mid r^{B-1}$, and $(b,r)=1$. Let
```math
q_0=\min\{|q|:q\in\mathbb Z,\ b\mid q,\ q\equiv-1\bmod r\}.
```
Then the exact limit is $`q_0 F_{*,r}/(2r)`$. The congruence condition matters: for composite radix one must not automatically replace $q_0$ by $b$.

## Grid reduction

Consecutive errors yield $`\|\theta g_{t+J}-(r^J\theta+1/r)g_t\|\le(1+r)\delta w_t`$ for a phase of weighted error $\delta$. The recurrence row matrices are exactly the same integer matrices as in the binary note. The well-conditioned local pair pins $(\theta,r^J\theta+1/r)$ within $O_r(\delta)$ of a rational vector with denominator dividing its $\asymp J^2$ determinant. The full integer row span on the polynomial window implies this vector is integral when $\delta RJ^2$ is sufficiently small, as every row pairing is then an integer. Name the integer coordinates $u,v$. Thus
```math
q=rv-1-r^{J+1}u\equiv-1\bmod r,\quad
|q|=O_r(r^J\delta),\qquad
\theta=u+q/r^{J+1}+O_r(\delta r^{-J}).
```
Since $P_n\equiv g_n\bmod r$, the exact congruence for such $q$ is
```math
\frac{qV_n}{r^{J+1}}-\frac{g_n}{r}
\equiv qr^{n-1}S^*-\frac{qT_{n+J}}{r^{J+1}}\pmod1.
```
Here $T_n=O_r(n+2)$ and $V_n=O_r(r^J(n+2))$. Consequently $`\|qr^{n-1}S^*\|\le C_r\delta w_n`$, and consecutive signed residuals satisfy $e_{n+1}=re_n$ once $(1+r)C_r\delta(R+J+2)<1$. At $B$ this yields a rational approximant of denominator dividing $|q|r^{B-1}$, at distance $O_r(\delta R/(|q|r^R))$. If $r^J\delta$ is bounded, $q$ is bounded and coprime to $r$. Therefore along an infinite subsequence of bounded scaled errors the approximants eventually equal $`S^*`$; the stated denominator restriction follows.

## Sharp limit and constant

Uniformly in $k\to\infty$, $T_k/(k+2)$ differs from $\frac12\sum_{j\ge1}r^{-j}\varphi(k+j)/(k+j)$ by $O_r(1/k)$. The progression averaging argument in the binary limit note carries over verbatim with weights $r^{-j}$, whose sum is $\le1$. Thus the maximum of $T_{J+n}/w_n$ tends to $`F_{*,r}/2`$, and the same limit already holds over $\sqrt J\le n\le2\sqrt J$.

In the rational case use a signed $q$ attaining $q_0$ in the exact congruence to get the upper bound. For a minimizing phase the upper bound guarantees $\delta=O_r(q_0r^{-J})$. Localize it as above and let $J$ grow. Its $q$ is bounded, belongs to the prescribed congruence class, and must be a multiple of $b$ because the finite-denominator approximants equal $`S^*`$. Its phase residual at row $n$ is $hV_n-qT_{J+n}/r^{J+1}$ for $h=O_r(r^{-2J})$; this is $o(1)$ uniformly, so no other integer representative is nearer. At the maximizing row with $n\asymp\sqrt J$, the rescaled weighted contribution of $hV_n$ is $O_r(J^{-1/2})$. Hence the lower bound matches, as $|q|\ge q_0$.

For checks in nonbinary bases, the following exact truncated numerators and denominators exhaust residues modulo $Q=9699690$ for prime cutoff 19. The maximum occurs at residue zero in each row. Each ratio $L_r$ is a lower bound for $`F_{*,r}`$, since all further primes exceed the truncation length and their residues can independently avoid every retained lag. The upper bound is $L_r+r^{-K}/(r-1)$.

| Radix | Truncation $K$ | Numerator | Denominator |
| ---: | ---: | ---: | ---: |
| 3 | 18 | 1593398871325618 | 3757858642948410 |
| 4 | 14 | 766920222508434 | 2603740708208640 |
| 5 | 12 | 536190433686505 | 2368088378906250 |
| 6 | 11 | 647996510143788 | 3519018976112640 |
| 10 | 8 | 102550060515045 | 969969000000000 |

Reproduce with $a[i]=Q f_{19}(i)$ on residues, $v_0=\sum_{j=1}^K r^{K-j}a[j]$, and $v_{i+1}=r(v_i-r^{K-1}a[(i+1)\bmod Q])+a[(i+K+1)\bmod Q]$; take the maximum over $0\le i<Q$.

### Residue zero is not globally optimal

Despite the finite table, the all-zero prime residue configuration is strictly suboptimal at every fixed $r$. Choose a large prime $p$ with $r\varphi(p-1)/(p-1)<1/2$: take a fixed primorial $M$ with $\varphi(M)/M<1/(2r)$, and use Dirichlet's theorem for $p\equiv1\bmod M$. Retain residue zero at all primes other than $p$ and choose $n=1\bmod p$ instead of zero. In the infinite lag sum this removes the $p$-factor at $j=p$ (gain $r^{-p}/p$), and introduces it at $j=p-1$ (loss $`r^{-p}r\varphi(p-1)/(p(p-1))`$). Other newly penalized lags start at $2p-1$ and their total loss is at most $r^{-(2p-1)}/(p(1-r^{-p}))$. Other gains can be discarded. The net gain is positive for large $p$. Each finite cutoff accommodates the chosen residues by the Chinese remainder theorem and has at least the value of this infinite configuration, because omitting factors only increases terms. Accordingly $`F_{*,r}>\sum_{j\ge1}r^{-j}\varphi(j)/j`$ even where the finite maximizer above is zero.

The classification does not decide which branch holds for any fixed radix in the open totient-coefficient problem.
