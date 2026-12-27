# Reduced fractions from the two Markoff companions

**Research draft, 27 December 2026.** This is a partial result by OpenAI Codex for Cinna Davis’s project. The unrestricted uniqueness question remains open. The tracking issue is https://github.com/1337isnot1337/solved-conjectures/issues/400 .

Suppose that two different sorted positive integer Markoff triples have the same maximum,
```math
 a^2+b^2+M^2=3abM,\qquad c^2+d^2+M^2=3cdM .
```
We call this a collision. For the conjecture see page 2 of https://arxiv.org/pdf/math/0612620#page=2 and https://www.proofatlas.ai/open-problems/#problem-uniqueness-conjecture-for-markov-numbers .

**Theorem.** Order the two triples so that $`a\lt c`$. Take either choice of each sign $`\sigma,\tau\in\{-1,1\}`$ and write
```math
 D=3M+2\sigma,\qquad S=b+\sigma a,\qquad W=d+\sigma c,\qquad
 \frac{S+\tau W}{D}=\frac{k}{q}
```
in lowest terms, with $`q>0`$. Then
```math
 M\lt 10^{36}q^{15/2}.
```
In particular, if $`P`$ is **any odd prime power** dividing either $`D`$, then
```math
 M\lt 10^{36}(D/P)^{15/2}.
```
Indeed $`S^2\equiv W^2\equiv-M^2\pmod D`$ by the equations. Since the only common prime of $`D,M`$ can be two, $`P`$ divides one of $`S+W,S-W`$. For that sign $`q\mid D/P`$.

The previous result was $`M\le10^{12}(D/P)^{11}`$ at https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md . The new bound improves the exponent. Keep the smaller of the two upper bounds for any particular evaluation. The large constant here simplifies the numerical estimates.

The main device is a change of the two rational coordinates that gives an exact common value of two quadratics. A congruence modulo three rules out equality with either of the first two approximations to one coordinate. Two resulting nonzero integers control different ranges of $`c`$. In the remaining range, the estimates force one of two exact linear relations, and each is incompatible with the error terms.

## Initial estimates

We use the elementary calculations in https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md#the-two-norm-equations and https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md#a-small-denominator-for-either-companion . They give $`a\lt c\lt d\lt b\lt M`$, no coordinate divisible by three, $`S>W>0`$, and, on setting
```math
 r=b/M,\quad z=d/M,\quad h=3k/q,\quad f_j(x)=x^2-3jx+1,
 \quad t=q^2 f_a(h)=q^2-9akq+9k^2,
```
the bounds
```math
\begin{aligned}
 &1/(3a)\le r\le 1/a,\quad 1/(3c)\le z\le1/c,\quad c^2\le M,
 \\ &1\le k\le 2q/a,\quad 1\le |t|\le 61q^2a/c,\quad 2M\le153q^3c^4 .
\end{aligned}
```
For clarity about reduction, the last bound uses $`P_0=D/q`$ only as an integer. For $`n=2k-q(a+\tau c)`$ the two equations yield
```math
 nS=k(k/q-\tau c)D-\sigma q(a^2-c^2).
```
Squaring modulo $`P_0`$ gives $`P_0\mid 9q^2(a^2-c^2)^2+4n^2`$, which gives the same estimate. We will use $`3\nmid q`$, $`t\equiv1\pmod3`$ and $`\gcd(t,q)=1`$.

## Two integers that cannot vanish

Define
```math
 R_a=3a-2r,\quad R_c=3c-2z,\quad \eta=\frac{2\sigma\tau}{3M},
 \qquad
 G_a=\frac{R_a-\eta R_c}{1-\eta^2},\quad
 G_c=\frac{R_c-\eta R_a}{1-\eta^2}.
```
We have $`R_j=G_j+\eta G_{j'}`$ for the other index $`j'`$. Hence
```math
 G_a^2-G_c^2=9(a^2-c^2),\qquad
 G_a+\tau G_c=3(a+\tau c)-2h.
```
For the first identity use $`R_j^2=9j^2-4-4j^2/M^2`$. For the second divide $`R_a+\tau R_c`$ by $`1+\tau\eta`$. Thus, with $`\beta=(3c-G_c)/2`$,
```math
 f_a(h-\tau\beta)= f_c(\beta),\qquad
 \beta=z+\eta G_a/2,\qquad |\beta-z|\le 2a/M.
```
Here $`|G_a|\le (3a+2c/M)/(1-4/(9M^2))\le 5a`$ since $`M\ge5`$. There is also a useful residue,
```math
 G_c/3=\frac{3M(3cM-2d)-2\sigma\tau(3aM-2b)}{9M^2-4}
 \ \equiv\ -\sigma\tau b\not\equiv0\pmod3 .
```
In particular $`\beta`$ cannot be $`1/(3c)`$, since its reduced denominator is prime to three. Nor can it be $`3c/(9c^2-1)`$, since that would give $`G_c/3=c-2c/(9c^2-1)\equiv0\pmod3`$.

Put
```math
 A=aq-2k,\qquad B=q(qc+\tau A),\qquad
 \ell=ct+\tau qA,\qquad N=9c\ell+q^2-t .
```
The expression $`3\tau B/q^2=G_a+\tau G_c`$ cannot vanish by the difference of squares. Cancelling the quadratic terms in the equality of the two $`f`$ values now gives
```math
 \beta=\frac{q^2-t}{3B},\qquad
 \ell=B(1-3c\beta),\qquad
 N=3B(3c-(9c^2-1)\beta).
```
Consequently $`\ell,N`$ are **nonzero integers**. They satisfy
```math
\begin{aligned}
 |\ell|&\le36(q^2/c+q^2ac^2/M),
 \\ |N|&\le400(q^2/c^2+q^2ac^3/M).
\end{aligned}
```
Indeed $`|B|\le6q^2c`$ and $`3cz-1=z^2+c^2/M^2\le2/c^2`$. Also
```math
 (9c^2-1)z-3c=z^3+(z+3c)c^2/M^2
 \le 1/c^3+4c^3/M^2 .
```
Substitute $`|\beta-z|\le2a/M`$ and $`c\le M`$ to get both estimates.

## A narrow range for the coordinates

Suppose for a contradiction that $`M\ge10^{36} q^{15/2}`$. The initial bound involving $`c^4`$ gives $`c>10^8 q^{9/8}`$. We first show $`c\le250q^2`$. Define
```math
 \delta=q-9ak,\qquad t=q\delta+9k^2.
```
We have $`\delta\ne0`$ because three does not divide $`q`$.

* If $`|t|\ge q/2`$, then $`c\le122aq\le244q^2`$.
* If $`|t|\lt q/2`$, then $`9k^2\ge q/2`$, so $`a\le9\sqrt q`$ and $`c\le61q^2a\le549q^{5/2}`$. Thus $`36q^2ac^2/M\lt1/2`$. The upper bound on $`|\ell|`$ together with $`|\ell|\ge1`$ gives $`c\le72q^2`$.

Now $`ac^3/M\le2\cdot250^3/10^{36}`$, so the upper bound on $`|\ell|`$ simplifies. The lower bound $`|N|\ge1`$ and $`400q^2/c^2\lt 1/2`$ give the next restriction. In summary,
```math
 |\ell|\le37 q^2/c,\qquad ac^3\ge10^{33} q^{11/2},\qquad
 10^{10}q^{3/2}\le c\le250q^2 .
```

From $`ct=\ell-\tau qA`$ we obtain the exact identity
```math
 E:=t-9\tau A\ell/q
     =\frac{Nt-9\ell^2+t^2}{q^2},\qquad
 v:=t-9\tau a\ell=E-18\tau k\ell/q .
```
Both cases below will use
```math
 \frac{|Nt|}{q^2}\le24400\left(\frac{q^2 a}{c^3}+\frac{q^2a^2 c^2}{M}\right).
```

### Excluding small values of the quadratic

Suppose $`|t|\lt q/2`$. Substituting $`a\le9\sqrt q`$ and the range for $`c`$ gives $`|Nt|/q^2\lt1/100`$ and $`9\ell^2/q^2\lt1/100`$. Hence $`|E|\lt1/2`$. But $`v\equiv1\pmod3`$. It follows that
```math
 1/2\le18k|\ell|/q\le1332q^2/(ac).
```
Combining $`ac\le3000q^2`$ with $`ac^3\ge10^{33} q^{11/2}`$ yields $`a\le q^{1/4}`$ after cubing the first inequality and dividing. Hence $`c\ge10^{11}q^{7/4}`$. This gives
```math
 |t|,|\ell|\le T:=61q^2a/c\le10^{-8}\sqrt q,\qquad |N|\le q ,
```
where the last inequality follows from the upper bound on $`|N|`$ with $`c\le250q^2`$ in its second term.

One more cancellation is necessary because $`k\ell/q`$ could be large. Since $`9A^2=(9a^2-4)q^2+4t`$, we have
```math
 t^2-9(9a^2-4)\ell^2=E(2t-E)+36t\ell^2/q^2 .
```
The left side is an integer congruent to one modulo three. The right side has absolute value at most $`8T^2/q+36T^3/q^2\lt1`$, using $`|E|\le T/q+10T^2/q^2\le2T/q`$. This is impossible.

### The remaining alternative

We have $`|t|\ge q/2`$, so $`c\le122aq`$. Using $`ac^3\ge10^{33} q^{11/2}`$ now gives
```math
 a\ge 10^6 q^{5/8},\qquad k\le2\cdot10^{-6}q^{3/8},\qquad
 1\le|\delta|\le62qa/c,\qquad |t|\ge q|\delta|/2 .
```
For the third inequality use $`|\delta|\le|t|/q+9k^2/q`$ and $`qa/c\ge1/122`$. For the last use $`9k^2/q\lt1/2`$.

Set $`m=\tau\ell-k\delta`$. We claim
```math
 9|k^2-am|\le 1/100+24400 q^2a^2c^2/M .
```
Indeed $`9(k^2-am)=v-\delta^2`$. The identity for $`v`$ and the bound on $`|Nt|/q^2`$ reduce the claim to
```math
 24400q^2a/c^3+9\ell^2/q^2+18k|\ell|/q+
 \left|t^2/q^2-\delta^2\right|\lt1/100.
```
Here the third term is at most $`1332q^2/(ac)`$, and the last at most $`4464 q^2/(ac)+81k^4/q^2`$ by expanding $`t=q\delta+9k^2`$. The bounds on $`a,c,k`$ give the inequality, using also $`a\le2q`$ in the first term.

**Case 1.** Suppose $`2k^2\lt a`$. The right side of the claim is less than $`a`$, since $`q^2ac^2/M\le2\cdot250^2/10^{36}`$. Thus $`|m|\lt1`$, so $`m=0`$. Using the claim again gives
```math
 k^2\le4000 q^2a^2c^2/M,\qquad ac\ge10^{16}kq^{11/4}.
```
From $`c\le122aq`$ and $`a\le2q`$ we deduce $`a\ge10^6 q^{7/8}`$ and $`c\ge10^{15} q^{7/4}`$. In particular $`k\le2\cdot10^{-6}q^{1/8}`$ and $`|\delta|\le10^{-12}q^{1/4}`$.

The equality $`\tau\ell=k\delta`$ implies $`t\mid qA-k\delta`$. Multiplying by $`9k`$ and substituting $`9ak=q-\delta`$ and $`9k^2\equiv-q\delta\pmod t`$ shows that $`t\mid q(q^2+q\delta+\delta^2)`$. Cancel $`q`$, multiply by $`\delta^2`$ and use the same congruence to obtain
```math
 t\mid \delta^4-9k^2\delta^2+81k^4 .
```
This integer is positive by completing the square. It is bounded by $`\delta^4+81k^4\lt q|\delta|/2\le|t|`$, a contradiction.

**Case 2.** Suppose $`2k^2\ge a`$. Then $`a\le 2q^{2/3}`$ and $`c\le244q^{5/3}`$. The right side of the claim is now less than one. Hence $`am=k^2`$, so $`m>0`$. In addition $`k/m=a/k\ge a^2/(2q)>2`$.

Substituting $`v=\delta^2`$, $`\tau\ell=k\delta+m`$ and $`q=9ak+\delta`$ in the identity for $`E`$ gives
```math
 Nt=9(k^2\delta^2+4km\delta+m^2+9k^4).
```
To cancel the terms of largest size, multiply by $`\delta^2`$ and use $`t=\delta^2+9ak\delta+9k^2`$ and $`am=k^2`$ once more. This gives
```math
 N\delta^2-9km\delta+9m^2
  =9\frac{(k\delta+m)(k\delta+2m)\delta^2+9m^2k^2}{t}.
```
The numerator is positive since $`k>2m`$ and $`|\delta|\ge1`$. Yet the right side has absolute value at most
```math
 54 k^2|\delta|^3/q+162 m^2 k^2/q\lt1 .
```
Indeed
```math
\begin{aligned}
 k^2|\delta|^3/q &\le 4\cdot62^3 q^4a/c^3
 \le 10^{-27}a^2/q^{3/2}\le 4\cdot10^{-27},
 \\ m^2 k^2/q &= k^6/(a^2q)\le64q^5/a^8\le64\cdot10^{-48}.
\end{aligned}
```
This contradicts integrality of the left side. Both cases are excluded, proving the theorem.
