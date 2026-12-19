# No constant-denominator balanced four-prime extension

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This closes the entire constant-$`B`$ subcase left in [four-prime-rational-shape.md](four-prime-rational-shape.md). It extends the preliminary [square-class obstruction](four-prime-constant-pell-obstruction.md) from $a^2-1=3b^2$ to every rational slope.

**Proposition.** Let $d,t$ be positive integers with $\gcd(t,d)=1$. In the balanced formulas with two quadratic denominators, no positive constant $B$ admits integer $q,r,s$. In particular none gives four primes, since the first prime $t+d$ forces $\gcd(t,d)=1$.

**Setup.** In this branch, with $D=t(t+d)$ and $S=D/d$, the corrected identities and parameterization are
```math
q=S+u(S+\ell),\qquad r=S+(S+g-\ell)/u,\qquad Bs=Sqr+1/d,
```
```math
\ell=at+da(a+1)/2,\quad g=da^2,\quad B=d^2a^2(a^2-1)/4,
```
where $u>0$, $a$ are rational and $|a|>1$. Choose the unique positive squarefree integer $k$ with $a^2-1=kb^2$ for a rational $b$. If $q,r,s$ are integers, then
```math
K=dB=dqr-D(q+r)\in\mathbb Z,\qquad Ks=Dqr+1,
```
so $\gcd(D,K)=1$. Put
```math
M=d(S+\ell)=\frac{(2t+d(1+a))^2+k(db)^2}{4},\qquad
L=d(S+g-\ell)=\frac{(2t+d(1-a))^2+k(db)^2}{4}.
```

**Integrality and odd prime factors of the norms.** Write $a=A/C$ in lowest terms. For a prime $P\mid C$, with $e=v_P(C)>0$, integrality of $K=d^3a^2(a^2-1)/4$ gives $3v_P(d)\ge 4e+v_P(4)$, so $v_P(d)>e$. No such $P$ divides $k$, by parity of valuations in $a^2-1=kb^2$. At denominator primes $v_P(b)=v_P(a)$; at other primes $b$ is integral because $k$ is squarefree. In particular $da,db$ are integers, and both are divisible by every prime dividing $d$.

For even $d$, the expanded formula
```math
M=t^2+(d+da)t+(da)(d+da)/2
```
and the corresponding formula for $L$ with $a$ replaced by $-a$ show that both are odd integers. For odd $d$, $a,b$ are integral at 2. If $a$ is odd, then $K$ is even, as is $D$, a contradiction. Otherwise $a$ is even, $b$ is odd, and $k\equiv3\bmod4$; the two squared arguments in each norm are odd, yielding integral $M,L$. All these norms are positive.

If an odd prime $P$ divides $d$, then $M,L\equiv t^2\not\equiv0\bmod P$. If $P\mid k$ but $P\nmid d$, then $P\mid K$, $a\equiv\pm1\bmod P$, and the norms reduce to $t^2$ and $(t+d)^2$ in some order. Neither vanishes. If an odd prime $P$ has $-k$ a quadratic nonsquare modulo $P$ and divides either norm, that norm forces $P\mid db$ and $P\mid 2t+d(1\pm a)$. Since $P\nmid d$, we get $a\equiv\pm1\bmod P$ and then $P\mid D$. Also $P\mid K$, a contradiction. Thus every odd prime divisor of $M,L$ splits in the quadratic field of discriminant
```math
\Delta=\begin{cases}-k&k\equiv3\bmod4,\\ -4k&\text{otherwise}.\end{cases}
```
When $d$ is even, 2 is absent. When $d$ is odd, the preceding parity argument gives $k\equiv3\bmod4$. If $k\equiv3\bmod8$, the two odd squares in each norm yield numerator 4 modulo 8, so 2 is again absent. If $k\equiv7\bmod8$, then $\Delta\equiv1\bmod8$ and 2 splits. It follows that $M,L$ are both coprime to $\Delta$, and every prime factor of each has quadratic character $+1$.

**The character of the ratio.** Define $W=dq-D=uM$ and $Z=dr-D=L/u$. Their product is $ML=D^2+dK$. Thus $Wr=Dq+K$ and the exact relation
```math
W(Ks-1)=W Dqr=D^2q^2+DKq
```
gives $-W\equiv(Dq)^2\bmod K$. The reduced positive numerator of $u$ divides $L$ and the denominator divides $M$, by integrality of $W,Z$. Hence the Kronecker character $\chi_\Delta$ at $u$, interpreted by the ratio of character values, is $+1$.

Conversely, for each odd $P\mid k$, $P\mid K$. The residues $D,q,M$ are units modulo $P$, and $M$ is a square modulo $P$ by the norm formula. Thus $u=W/M$ is minus a nonzero square modulo $P$. To compute the 2-part of the character when $\Delta$ is even:

- If $k\equiv1\bmod4$, then $d$ is even and $M\equiv1\bmod4$. Indeed, when $a$ is integral at 2 it must be odd. If $d\equiv2\bmod4$, the two nonconstant terms of the expanded norm are 0 modulo 4; if $4\mid d$ the same is immediate in the integral case. If $a$ has an even denominator, then $4\mid d$ and $da$ is even; the two terms cancel modulo 4 because $t$ is odd and $x t+x^2/2$ is 0 modulo 4 for each even $x=da$. If $4\mid d$, the identity $dq=D+uM$ gives $u\equiv-1\bmod4$. Otherwise $a$ is odd and $4\mid K$ (use $8\mid a^2-1$ and even $d$), giving the same from $-W\equiv(Dq)^2\bmod K$.
- If $k$ is even, $a$ is integral at 2 by the valuation parity argument and must be odd. Then $b$ is even. We have even $d$ and $8\mid K$. In $M=(t+d(1+a)/2)^2+k(db/2)^2$ the first argument is odd and $db/2$ is even, so $M\equiv1\bmod8$. Consequently $u\equiv-1\bmod8$.

By quadratic reciprocity, the primitive character $\chi_\Delta$ decomposes as one Legendre factor at each odd prime dividing $k$ and, if $\Delta$ is even, one factor of modulus 4 or 8. The preceding residues give the same value at $u$ as at $-1$ in each factor. But $\Delta<0$ implies $\chi_\Delta(-1)=-1$, in contradiction with $\chi_\Delta(u)=1$. This rules out the constant-$`B`$ branch.

**Exact checks.** Enumerated the 31 positive squarefree $k\le47$ and reduced positive $z=i/j$ with $i,j\le7$, using $a=(1+kz^2)/(1-kz^2)$ and $b=2z/(1-kz^2)$, ignoring poles. For each reduced denominator $C$ of $a$, tested $d$ in the union of $1,\ldots,60$ and $C^2,2C^2,3C^2,4C^2$, with $1\le t\le16$. Of 64,111 coprime $(t,d)$ pairs after integrality of $K$, 7,451 passed $\gcd(D,K)=1$ (4,173 with $C>1$). Trial division verified all prime factors of 14,902 norms split, and the stated 2-part congruences were checked in 3,936 cases. The proof is independent of these bounds.

Still open in this approach: the asymmetric nonconstant balanced branch, and the other unresolved degree patterns. This does not resolve the original infinitude conjecture.
