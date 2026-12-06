# Constant-denominator balanced formulas: a square-class obstruction

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

This continues the corrected two-quadratic branch in [four-prime-rational-shape.md](four-prime-rational-shape.md). In that branch, after adjoining first prime $p=t+d$, put $D=t(t+d)$ and $S=D/d$. The next denominators have the form
```math
q=S+u(S+\ell),\qquad r=S+(S+g-\ell)/u,\qquad Bs=Sqr+1/d,
```
where $u>0$ is rational. In the positive constant-$`B`$ case,
```math
\ell=at+d\,a(a+1)/2,\qquad
g=da^2,\qquad B=d^2a^2(a^2-1)/4,\qquad |a|>1.
```
Here $a$ is rational and $d$ is a positive integer.

**Proposition.** If $a^2-1=3b^2$ for some rational $b$, there is no positive integer seed $t$ coprime to $d$ for which $q,r,s$ are all integers. In particular there is no extension with prime $p=t+d$. This includes $a=2$ for every gap $d$ and includes nonintegral slopes such as $a=19/13$.

**Proof.** If $q,r,s$ are integers, then
```math
K=dB=dqr-D(q+r)\in\mathbb Z,\qquad Ks=Dqr+1,\qquad \gcd(D,K)=1.
```
Write $a=A/C$ in lowest terms with $C>0$. For a prime $P$ dividing $C$, put $e=v_P(C)>0$. The integrality of $K=d^3 a^2(a^2-1)/4$ gives $3v_P(d)\ge 4e+v_P(4)$, hence $v_P(d)>e$. The prime 3 does not divide $C$: otherwise $v_3(a^2-1)=-2e$ would be even while $v_3(3b^2)$ is odd. Also $b$ is 3-adically integral, $a\equiv\pm1\bmod3$, and $v_P(b)=v_P(a)$ at every prime dividing $C$. At every prime other than 3 where $a$ is integral, so is $b$.

Define the positive integers
```math
M=d(S+\ell)=\frac{(2t+d(1+a))^2+3(db)^2}{4},\qquad
L=d(S+g-\ell)=\frac{(2t+d(1-a))^2+3(db)^2}{4}.
```
Indeed $da,db$ are integers. For even $d$ they are both even, by the strict valuation inequality if $a$ has an even denominator. Then $t$ is odd and the expanded numerators $M,L$ are odd. For odd $d$, both $a,b$ are 2-adically integral. The Pell relation implies opposite parity. If $a$ is odd then $K$ is even (an odd square is 1 modulo 8), contradicting $\gcd(D,K)=1$ since $D$ is even. Otherwise $a$ is even and $b$ is odd, so the two squares in each expression have odd inputs; their weighted sum is 4 modulo 8. This also gives integral odd $M,L$.

No odd prime $P\equiv2\bmod3$ divides $M$ or $L$. Otherwise the displayed norms force $P\mid db$ and $P\mid 2t+d(1\pm a)$: a nonzero square root of $-3$ would give a nontrivial cube root of unity modulo $P$. If $P\mid d$, then $P\mid da$ (also for a denominator prime), forcing $P\mid t$. If $P\nmid d$, then $P\mid b$ and $a\equiv\pm1\bmod P$. The second divisibility gives $t\equiv0$ or $-d\bmod P$, so $P\mid D$; but $P\mid K=3d^3a^2b^2/4$ as well. Either is impossible.

Finally $3\mid K$ and $3\nmid D$. If $3\mid d$, then $M,L\equiv t^2\equiv1\bmod3$. If $3\nmid d$, then $t\equiv d\bmod3$, $D\equiv2\bmod3$, and substituting $a\equiv\pm1$ again gives $M,L\equiv1\bmod3$. Consequently every prime factor of either $M$ or $L$ is 1 modulo 3. From $dq=D+uM$ and $dr=D+L/u$, the reduced denominator of $u$ divides $M$ and its numerator divides $L$. Thus $u\equiv1\bmod3$. For $3\mid d$, the first equation now reads $0\equiv2\bmod3$. For $3\nmid d$, it gives $q\equiv0\bmod3$, contradicting $Ks=Dqr+1$. This proves the proposition.

Exact cross-check: parameterized $a^2-3b^2=1$ with $a=(1+3z^2)/(1-3z^2)$ and $b=2z/(1-3z^2)$, for reduced positive $z=i/j$ with $i,j\le12$. For $a=A/C$, took $d=kC^2$, $1\le k\le6$, and $1\le t\le60$. Of 20,043 coprime $(t,d)$ checks after the integrality filter on $K$, 3,638 also passed $\gcd(D,K)=1$, including 180 with $3\mid d$. Trial division of all 7,276 resulting $M,L$ values confirmed every prime divisor was 1 modulo 3. These checks are supplementary; the proposition is uniform in $d,t,a$.

Still open: the other square classes of $1-a^2$, the nonsymmetric nonconstant-$`B`$ branch, and unrestricted #313. The proof uses the modulus 3 norm explicitly and does not presume the argument transfers to every imaginary quadratic field.
