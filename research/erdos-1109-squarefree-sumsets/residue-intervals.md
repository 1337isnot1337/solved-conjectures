# How often the allowed residues must alternate

Fix $0<2\alpha<\gamma\le1$ and put $Q=N^\alpha$. Suppose $A\subseteq[1,N]\cap\mathbb Z$ has $m\ge N^\gamma$ elements and $A+A$ consists of squarefree integers. There is an $s=s(\alpha,\gamma)>0$ such that, for all sufficiently large $N$, all but an $O(Q^{-s})$ proportion of the primes $Q<p\le2Q$ have the following property.

Choose any $1\le b,v\le Q^s$. In the usual cyclic order on the residues modulo $p^2$, **every** set $U$ containing $bv^{-1}A\bmod p^2$ and satisfying $U\cap(-U)=\varnothing$ has at least $Q^s/2$ runs of consecutive residues. In particular one may complete the occupied residues by choosing one member of each unused opposite pair, choose $b,v$ separately for each prime, or leave the occupied residues as they are.

This is a necessary condition on a counterexample of polynomial size. The proof has no doubling assumption. The number of runs in a general choice of one residue from each opposite pair can be of order $p^2$, so the condition leaves an unrestricted gap.

## A reciprocal-square sum

Write $e(t)=\exp(2\pi i t)$. Fix $0<d<C$. Let $L\to\infty$, $0\le w\le1$, and $L^d\le T=|D|/L^2\le L^C$, with real $D$. Uniformly in these parameters,

```math
\left|\sum_{L\lt n+w\le2L} e\!\left(\frac{D}{(n+w)^2}\right)\right|
  \ll_{d,C} L^{1-\eta}
```

for some $\eta(d,C)>0$. Here and below a sum over $n$ is over integers. To verify uniformity, put $t=\log T/\log L$, $j=\max(0,\lfloor t-1/2\rfloor)$, and $H=\lfloor L^{1/(4(C+1))}\rfloor$. Apply $j$ van der Corput differencing steps with positive shifts $h_i\le H$. On each resulting overlap, the second derivative of the differenced phase has constant sign and absolute value comparable, with constants depending only on $C$, to

```math
\lambda=L^{-2} T L^{-j}\prod_{i=1}^j h_i .
```

Indeed, each finite difference integrates one derivative over an interval of length $h_i$, and the derivative of order $j+2$ of $D/(x+w)^2$ has constant sign and size comparable to $|D|L^{-4-j}$ there. This includes $j=0$. Since $j\le C$, $L^{\min(d,1/2)}\le L^2\lambda\le L^{7/4}$. The second derivative estimate gives $O(L\sqrt\lambda+\lambda^{-1/2})=O(L^{1-\min(1/8,d/2)})$. At each preceding step the square of the normalized sum is bounded by a constant times $H^{-1}$ plus the largest normalized correlation. There are only boundedly many steps, proving a power saving. [Olivier Robert, equations (5) and (6), Theorem 1](https://doi.org/10.1016/j.indag.2015.11.009)

## Averaging over moduli

The next argument applies to any $A$ of the stated size. Fix $\delta>0$ such that $2+2\delta<\gamma/\alpha$, and fix $0<\rho<\min(1/4,\delta/2)$. For $1\le b,v\le Q^\rho$, $1\le h\le Q$, and $Q<q\le2Q$ coprime to $v$, let

```math
F_q=\sum_{a\in A} e\!\left(\frac{hb\bar v_q a}{q^2}\right),
\qquad v\bar v_q\equiv1\pmod{q^2}.
```

There exists $\eta_0>0$ depending only on $\alpha,\gamma$ and these fixed choices such that

```math
\sum_{\substack{Q\lt q\le 2Q\\(q,v)=1}} |F_q|^2 \ll m^2 Q^{1-\eta_0}.
```

Expand the square and write $D_0=a-a'$. The number of pairs with $|D_0|\le Q^{2+\delta}$ is at most $m(2Q^{2+\delta}+1)$. Bounding their inner sums by $O(Q)$ gives $O(m^2Q^{1-\delta})$.

For a remaining pair, group $q$ by its invertible residue $r\bmod v$, choosing $0\le r<v$. Write $v\bar v_q=1+k_q q^2$. Then $k_q\equiv-r^{-2}\pmod v$, so the factor $e(hbD_0 k_q/v)$ is constant on the class. For $v=1$ this factor is identically one. Put $q=vn+r$, $w=r/v$, and $L=Q/v$. The other factor is $e(D/(n+w)^2)$ with $D=hbD_0/v^3$. Thus

```math
T=\frac{hb|D_0|}{v Q^2}\ge Q^{\delta-\rho},
\qquad T\le Q^{1+\rho+1/\alpha},\qquad Q^{1-\rho}\le L\le Q .
```

These bounds give fixed $d,C$ for the preceding estimate. Adding over at most $v$ classes costs $O(vL^{1-\eta})=O(Q^{1-(1-\rho)\eta})$. This proves the mean square estimate by summing over the far pairs.

## From Fourier averages to runs

For a prime $p$ in the dyadic interval let $D_p(b,v)$ be the supremum over circular half-open arcs $I$ of $`|\#\{a\in A:b\bar v_p a/p^2\bmod1\in I\}/m-|I||`$, where $|I|$ is arc length on the unit circle. The mean square over primes is bounded by the mean square sum over integers divided by the number of primes. The prime number theorem and Cauchy–Schwarz therefore give an average of $|F_p|/m$ bounded by $O(Q^{-\eta_0/2}\sqrt{\log Q})$. Apply the Erdős–Turán inequality with $\lfloor Q\rfloor$ harmonics and sum the weights $1/h$. Uniformly in $b,v\le Q^\rho$, the average of $D_p(b,v)$ is $O(Q^{-\kappa})$ for some $\kappa>0$. [Erdős and Turán, original paper](https://users.renyi.hu/~p_erdos/1948-03.pdf) and [Petko Proinov, Theorem A](https://doi.org/10.3792/pjaa.64.27)

Choose $0<s<\min(\rho,\kappa/4)$. Markov's inequality and a union bound over $b,v\le Q^s$ show that, except for an $O(Q^{-s})$ proportion of primes, every one of these discrepancies is at most $Q^{-s}$.

Finally, squarefreeness gives $A\cap(-A)=\varnothing$ after reduction modulo $p^2$, and multiplying by the unit $b\bar v_p$ preserves this. For a permitted $U$, let $R$ count its cyclic runs. Replace each residue $i\in U$ by the half-open arc $[i/p^2,(i+1)/p^2)$. The union consists of $R$ circular arcs. It has empirical mass one and length $|U|/p^2\le1/2$. The discrepancy bound on the individual arcs gives $1/2\le RQ^{-s}$, as claimed.

For comparison, Green and Harper study occupied classes modulo primes, and later inverse theorems treat short progressions with varying common differences modulo primes. Our proof uses the reciprocal-square phase along integer moduli. It only controls the specified family of dilations and the arc scale above. [Green and Harper](https://arxiv.org/abs/1311.6176) and [Croot, Mao and Yip](https://arxiv.org/abs/2510.08862)
