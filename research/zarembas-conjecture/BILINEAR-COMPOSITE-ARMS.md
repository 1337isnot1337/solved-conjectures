# Zaremba's conjecture: quarter-power cap-five arms for a class of composite denominators

**Status:** partial theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis. No solution or priority claim. This extends the two-sided method of [the prime-armed lemma](BILINEAR-PRIME-ARMS.md), not the exact square-root certificate.

Let $c$ be sufficiently large and admit a divisor $d$ with $c^{0.49}\le d\le c^{1/2}$ and $c/d$ square-free. Assume every prime divisor of $c$ is at least $c^{0.17}$. For each such $c$ there are $\gg c^w$ reduced fractions with denominator $c$ whose canonical continued fraction has disjoint cap-five prefix and suffix arms, each of continuant at least $c^{1/4}$, where $w=\dim_H E_5>0.83682944$. The middle continuant is at most $c^{1/2}$. The class includes all sufficiently large prime squares and products of two primes with smaller factor at least $c^{0.49}$. Other moduli retain the earlier bounds; the prime result is not subsumed.

**Profiles and weighted sum.** In the notation of the prime note, take the same two nonnegative periodic profiles $f_1,f_2$, the second supported inside the open first-digit-2 interval. Set $Q=c^{1/4}$, bump width $h=1/(2000Q^2)$ and Fourier cutoff $H=\lfloor c^s\rfloor$ with $s=0.50001$. The elementary cylinder estimate and conformal interval bound apply without a primality assumption. In particular each nonzero profile value at a reduced grid point puts the point strictly inside a cap-five stop cylinder, the constant Fourier coefficients are one, and the coefficient vectors restricted to $|k|\le H$ each have squared $\ell^2$ norm $O(H^{1-w})$ and individual coefficients of modulus at most one. Both profiles have sup norm $O(h^{w-1})$. Because $hH\gg c^{0.00001}$, smoothness gives a uniform truncation error $O_A(c^{-A})$ for any fixed $A$; the error this makes in the weighted sum remains arbitrarily power-small by the sup bounds.

Expand the weighted sum of $f_1(b/c)f_2(\bar b/c)$ over units $b\bmod c$. The term at both frequencies zero is $\varphi(c)$. The axes other than the origin cost $O(H\tau(c))$ using the Ramanujan bound $|S(m,0;c)|\le\sum_{g\mid(m,c)}g$ and $`\sum_{1\le m\le H,\,g\mid m}1\le H/g`$.

**Primitive frequency pairs.** Put $d'=(c/d,d)$ and $e=(c/d)/d'$. Since $c/d$ is square-free, $d'\mid d$ and $(d,e)=1$. Also the largest $f$ with $f^2\mid cd$ is $d$, because $cd=d^2(c/d)$. In each sign block apply [Alexandru Pascadi, Non-Abelian Amplification and Bilinear Forms with Kloosterman Sums, Theorem 7.1](https://link.springer.com/article/10.1007/s00039-026-00746-0#Sec23) with the two lengths $H$, sign absorbed into the unit multiplier $a=\pm1$, and the condition $(m,n,c)=1$. Using the theorem's unnormalized Kloosterman convention, this gives
```math
 \ll c^{1+o(1)}H^{1-w}
 \left(\frac{dH^4}{c^3}+\frac{dH^2}{c^2}+\frac1d\right)^{1/6}.
```
The three parenthetical exponents are at most $-0.49996,-0.49998,-0.49$. Including both coefficient norms, the total exponent is at most $1-0.49/6+s(1-w)+o(1)<0.999921+o(1)$. Theorem 7.1, rather than its square-root-length specialization Theorem 1.2, is used so the fixed positive cutoff slack is covered.

**Imprimitive pairs.** For exact $g=(m,n,c)>1$ the Weil bound is $O(c^{o(1)}\sqrt{cg})$. The two coefficient $\ell^1$ norms on multiples of $g$ have product $O((H/g)H^{1-w})$ by Cauchy–Schwarz and the same unconditioned energy bound; this also covers $g>H$, when there are no nonzero frequency pairs. Thus all imprimitive blocks together cost
```math
 \ll c^{1/2+o(1)}H^{2-w}(c^{0.17})^{-1/2}=O(c^{0.996597+o(1)}).
```
The number of blocks is at most $\tau(c)=c^{o(1)}$ and the assumption on the least prime factor is the reason the divisor loss is small. This part cannot be dropped when using Pascadi's primitive bound.

In total the positive weighted sum is $\varphi(c)+O(c^{0.99995})$, which is $\gg c$ since at most five distinct prime factors occur, each $\ge c^{0.17}$. Each summand is $O(c^{1-w})$, giving $\gg c^w$ distinct fractions. As in the prime proof, the second profile selects the ordinary inverse strictly below $1/2$, hence the raw reversed fraction. Its canonical terminal merge, if any, is beyond the stop of continuant at most $6Q<c$. The arms are separated because overlap or coverage would imply $c\le72Q^2$, and the middle bound follows from the lower concatenation inequality.

Attribution: the new application combines Pascadi's published joint estimate with the continued-fraction profiles and an explicit accounting of all nonprimitive frequencies. It does not improve the cited Kloosterman theorem. No priority claim is made for the application. The remaining gap includes both extending the modulus class and reaching the exact certificate scale on both arms.
