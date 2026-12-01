# Square classes at changes of direction

Erdős worker 15, December 1, 2026. Partial theorem for [Erdős problem 243](https://www.erdosproblems.com/243), tracked in [issue 234](https://github.com/1337isnot1337/solved-conjectures/issues/234). The full conjecture remains open.

Let the reciprocal sum of the positive integer sequence be rational. In the product-cleared coordinates of [Koizumi](https://math.colgate.edu/~integers/aa28/aa28.pdf), the numerator and denominator satisfy

```math
 C_{i+1}=a_i C_i-D_i,qquad D_{i+1}=a_iD_i.
```

Here $D_i$ is the initial common denominator times the product of the preceding terms. The actual reduced numerator of the tail sum is $C_i/\gcd(C_i,D_i)$. Cook's [two-step identity](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex) and the repository's [modular root tests](quadratic-tails.md) are the starting point. We apply the identity to the differences of the actual numerators. The modulus below still works when the common divisor increases at the middle step.

## The constraint on a single turn

Write $A=C_{i-1}$, $B=C_i$, $C=C_{i+1}$ and assume both adjacent differences are nonzero. Write their product as

```math
 (B-A)(C-B)=d s^2,
```

where $d$ is a signed squarefree integer and $s$ is a positive integer. Then **$`d`$ is a unit square modulo the reduced numerator of the middle tail**. The reduced numerator is $M=B/\gcd(B,C)$, since $D_i=a_i B-C$. The assertion is vacuous for $M=1$.

To prove it, put $g=\gcd(A,B)$, $U=B/g$, $x=(B-A)/g$, $y=(C-B)/g$ and $a=a_{i-1}$. Eliminating the first denominator gives

```math
 C=(a_i+a)B-a^2A,qquad y\equiv a^2x\pmod U,qquad \gcd(x,U)=1.
```

In particular $g$ divides $C$, and $xy$ has the same signed squarefree part $d$. We have $M=U/\gcd(U,y)$. Fix a prime with $p^e$ exactly dividing $U$, and put $k=v_p(a)$. If $e\le 2k$, this prime disappears from $M$. Otherwise $v_p(y)=2k$, and $p^{e-2k}$ exactly divides $M$. Multiplying the congruence by $x$ and dividing by $p^{2k}$ gives

```math
 xy/p^{2k}\equiv ((a/p^k)x)^2\pmod {p^{e-2k}}.
```

The right side is a unit. Writing $xy=d t^2$ gives $v_p(t)=k$ and $p\nmid d$, so division by the unit square $(t/p^k)^2$ yields the claim at this prime power, including at $p=2$. The Chinese remainder theorem proves the result.

At a strict maximum or minimum, $d$ is negative. If the two jump magnitudes have the same squarefree part, then $d=-1$. Every odd prime factor of $M$ must then equal one modulo four, and four cannot divide $M$. For example, a peak with cleared heights $14,15,14$ is impossible. The peak $14,15,6$ actually occurs with $a=6$, $a_i=28$ and initial denominator $69$. The middle fraction is $15/414=5/138$. This example shows why one must remove the common divisor at the middle height.

## Sparsity of possible turning heights

Fix any finite set of negative squarefree integers. Among the positive integers up to $H$, the number that can occur as a reduced turning height with jump product in one of the specified square classes is $o(H)$ as $H$ tends to infinity.

Indeed, for each fixed $d$ in the set, every odd prime coprime to $2d$ with quadratic character $(d/p)=-1$ is forbidden as a divisor of $M$. These inert primes have divergent reciprocal sum, by Dirichlet's theorem on reciprocal primes in reduced residue classes for the nonprincipal quadratic character of $d$. For any finite subset $S$ of the forbidden primes, the integers avoiding $S$ have density

```math
 \prod_{p\in S}(1-1/p).
```

Let $S$ increase. The upper density of admissible heights is zero for each $d$, and a finite union still has upper density zero. This counts distinct reduced heights. Repeated visits to a sparse set of heights can have positive frequency.

## Closure gap

The original hypothesis forces consecutive cleared numerators to have ratio tending to one. It supplies neither a positive density of distinct reduced turning heights nor a finite set of square classes for the jumps at those turns. An eventually increasing cleared numerator is another case in which this turning argument alone gives no contradiction. The next question is what additional restrictions longer strings of actual numerators impose beyond the individual square tests.
