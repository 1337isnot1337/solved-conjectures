# Power bounds for the three Markoff factorization tests

[Overview](README.md) · [Sources and checks](power-audit.md) · [Issue #400](https://github.com/1337isnot1337/solved-conjectures/issues/400)

**Prior work.** [Hu Tan and Ying Zhang](https://doi.org/10.5281/zenodo.23376954) had already obtained the exponent $`12/41`$ on 14 October 2026. The first test here increases the constant. The other two tests concern the companion numbers $`3M\pm2`$. See the [comparison of constants](power-audit.md#earlier-exponent-and-comparison-of-constants).

**Partial theorem.** Suppose that $`M`$ is the largest entry of two distinct
sorted positive integer solutions of
```math
a^2+b^2+M^2=3abM.
```
Write $`N`$ for the odd part of $`M`$. Then the following hold simultaneously.

1. There is a coprime factorization $`N=EF`$ with
   $`256T^{41}>(3M)^{12}`$ for **each** $`T=E,F`$.
   In particular both factors exceed $`M^{12/41}`$.
   They are the two reduced denominators in the
   [characteristic-root test](https://github.com/1337isnot1337/solved-conjectures/blob/1682e46ae643ef8296be557ddb53e4c189fcb62e/research/markov-uniqueness/README.md#complementary-factors-of-a-collision).
2. For either sign, put $`D=3M\pm2`$. If $`P`$ is any odd prime power
   dividing $`D`$, then $`M\le 10^{12}(D/P)^{11}`$.

Thus a maximum is unique if the odd part has no split in the indicated
range, or if either companion fails its test. For example, an odd
prime-power divisor of $`M`$ greater than or equal to $`N/M^{12/41}`$
suffices. Its entire contribution must lie in one factor and the other
would be too small. These are sufficient conditions for uniqueness.
They leave Frobenius's unrestricted conjecture open.

## The two norm equations

Here we derive the input of [Webster Heffern's collision analysis](https://hexagonmath.org/2611.00437v1)
in a form covering both parities. The quantitative estimate starts in the next
section.

Let the triples be $`(a,b,M)`$ and $`(c,d,M)`$. Recall the
[descent argument](https://github.com/1337isnot1337/solved-conjectures/blob/1682e46ae643ef8296be557ddb53e4c189fcb62e/research/markov-uniqueness/README.md#characteristic-roots-and-their-words).
For a sorted triple with $`b>1`$, the polynomial
$`X^2-3abX+a^2+b^2`$ is positive at zero and negative at $`b`$,
since $`a^2-(3a-2)b^2\lt0`$. Replacing $`M`$ by the other root
$`3ab-M`$ gives a smaller positive triple. This preserves the
pairwise gcds up to permutation. At $`b=1`$ the only possibilities
are $`(1,1,1)`$ and $`(1,1,2)`$. Thus each triple is pairwise
coprime. An equality of two entries would force them both to be one.
The two base cases have the unique maxima 1 and 2, since the
polynomial test gives $`M>b`$ for $`b>1`$. So for a collision
$`M>2`$ and both triples have strict ordering.
The function $`3Muv-u^2-v^2`$ increases strictly in either argument on
$`[1,M]^2`$. Thus we can arrange $`a\lt c\lt d\lt b\lt M`$.
No coordinate is divisible by three, since reducing the equation modulo
three would then force all three to be divisible by three. Every odd
prime dividing a coordinate is one modulo four, by the sum of the
other two squares. Also $`4\nmid M`$ by reduction modulo four.

Set $`s=M/N\in\{1,2\}`$ and define
```math
\begin{aligned}
 A&=bd-ac,& A'&=3Mac-bc-ad,
 \\ B&=bc-ad,& B'&=3Mad-ac-bd.
\end{aligned}
```
All are positive. For the primed quantities divide by $`ac`$ and $`ad`$
respectively and use $`b/a,d/c,c/d\le M`$. If $`s=2`$ then
$`a,b,c,d`$ are all one modulo four. Consequently all four quantities
are divisible by $`s^2`$ in both cases.

For either $`(U,V)=(A,A')`$ or $`(B,B')`$ we have
```math
 U^2+3MUV+V^2=M^4.
```
Indeed let $`w+w^{-1}=3M`$. Both $`b-aw`$ and $`d-cw`$ have norm
$`-M^2`$ under $`w\mapsto w^{-1}`$. Their product is $`A+A'w`$.
Conjugating just the second factor gives the product $`-B'-Bw^{-1}`$.
This proves the identities. Expansion also gives Srinivasan's identity
$`AB=M^2(ab-cd)`$.

For an odd prime power $`p^j`$ exactly dividing $`M`$, the ratios
$`b/a,d/c`$ modulo $`p^j`$ are square roots of minus one. They are
either equal or opposite, as the two factors of the difference of squares
cannot both be divisible by $`p`$. Accordingly exactly one of $`B,A`$
is divisible by $`p`$, and the product identity gives divisibility
by $`p^{2j}`$. Assign the block $`p^j`$ to $`F`$ for $`A`$ and to
$`E`$ for $`B`$. This proves $`EF=N`$ with coprime factors. It also
identifies the two denominators of the sum and difference of the
normalized characteristic roots, since changing the sign of either
root only interchanges the denominators, and the factor two cancels
from both fractions when present.

If $`p^{2j}\mid U`$ then also $`p^{2j}\mid V`$, since a smaller
valuation of $`V`$ would make $`V^2`$ the unique term of lowest
valuation in the norm equation. Divide both entries of the first pair
by $`s^2 F^2`$, and of the second by $`s^2 E^2`$. In either case, order
the resulting integers as $`x\le y`$. We obtain
```math
 x^2+y^2+3Mxy=T^4,\qquad T=E\ \text{or}\ F.
```
They are coprime. A common prime would divide $`T`$ and hence would
divide both $`A`$ and $`B`$, which was excluded.

## Two successive divisions

Take either equation. Since $`T\mid M`$, the integer
$`u=(x^2+y^2)/T`$ is positive and coprime to both $`x`$ and $`y`$.
Reduction modulo $`y`$ gives
```math
 T^4\equiv x^2,\qquad Tu\equiv x^2,\qquad
 x^2 u^4\equiv x^8\pmod y .
```
Thus $`v=(u^4-x^6)/y`$ is a signed integer. Reducing
$`v^2y^2=(u^4-x^6)^2`$ modulo $`u`$ and substituting
$`y^2\equiv-x^2`$ now gives
```math
 u\mid v^2+x^{10}.
```

The case $`v=0`$ forces $`u=x=1`$ by coprimality. Then
$`T=1+y^2`$ and $`3(M/T)y=T^3-1`$. The norm equation modulo
three forces $`3\mid y`$. Writing $`j`$ for the exponent of three in
$`y`$, the left side has valuation $`1+j`$, while
$`T^3-1=y^2(3+3y^2+y^4)`$ has valuation $`1+2j`$. This is impossible.

We claim $`y^2\le 2x^{12}u^7`$. If $`v\lt0`$ then $`y\le x^6`$.
Otherwise $`y\le u^4/v`$, and the second division gives
```math
 y^2\le u^7\frac{u}{v^2}
 \le u^7\left(1+\frac{x^{10}}{v^2}\right)
 \le 2x^{12}u^7 .
```
It follows that
```math
 T^7\le \frac{2^7 y^{14}}{u^7}\le 256(xy)^{12}.
```
Combining this with $`T^4>3Mxy`$ proves the first assertion.

## A small denominator for either companion

Fix $`\sigma\in\{-1,1\}`$ and write
```math
 D=3M+2\sigma,\qquad S=b+\sigma a,\qquad W=d+\sigma c .
```
In both cases $`S>W>0`$. For the plus sign use
$`(b-d)(3Mc-b-d)=(c-a)(3Mb-c-a)`$ from the two equations.
The second parenthesis on the right exceeds the one on the left, and
both are positive. Hence $`b-d>c-a`$.

The Markoff equations become
```math
 S^2+M^2=D(aS-\sigma a^2),\qquad
 W^2+M^2=D(cW-\sigma c^2).
```
Any odd prime power $`P\mid D`$ is coprime to $`M`$, so it divides
one of $`S+W,S-W`$. We use the expression
```math
 \frac{S+\tau W}{D}=\frac{k}{q},\qquad
 \tau\in\{-1,1\},\qquad k,q\in\mathbb Z_{>0}.
```
Here $`q=D/P`$ and $`k=(S+\tau W)/P`$. No reduction of the fraction is needed.

### Size and congruence

Put $`h=3k/q`$, $`r=b/M`$, $`z=d/M`$ and
$`f_j(t)=t^2-3jt+1`$. We have
```math
 \frac{1}{3a}\le r\le\frac1a,\qquad
 \frac{1}{3c}\le z\le\frac1c,\qquad c^2\le M ,
```
since $`M/3\le ab,cd\le M`$. Using $`D\ge2M`$ and
$`S\le 2M/a,\ W\le 2M/c`$ gives $`h\le6/a`$ and $`a\le 2q`$.
Moreover
```math
 |h-r-\tau z|
 \le\frac{2(r+z)+3(a+c)}{D}\le 5c/M,\qquad
 |h-r|\le 6/c .
```
The integer $`t=q^2 f_a(h)`$ is nonzero. The discriminant $`9a^2-4`$
lies strictly between consecutive squares $`(3a-1)^2`$ and $`(3a)^2`$.
Since $`f_a(r)=-a^2/M^2`$ and $`|h+r-3a|\le10a`$,
```math
 1\le |t|\le 61q^2 a/c,\qquad c\le122q^3.
```

We also have a direct divisibility. Subtract the two equations for
$`S,W`$ and substitute $`\tau W=kD/q-S`$. With $`n=2k-q(a+\tau c)`$
this gives
```math
 nS=k(k/q-\tau c)D-\sigma q(a^2-c^2).
```
The first term on the right is a multiple of $`P=D/q`$.
Square modulo $`P`$ and use $`9S^2\equiv-9M^2\equiv-4\pmod P`$.
Since $`a\ne c`$ and $`|n|\le 6qc`$, we obtain
```math
 P\mid 9q^2(a^2-c^2)^2+4n^2,\qquad
 2M\le D=qP\le 153q^3 c^4.
```
This proves $`M\le10^{12}q^{11}`$ when $`c\le256q^2`$.

### The large second coordinate

Now suppose $`c>256q^2`$. The earlier bound on $`t`$ gives
$`|t|\lt q^2/2`$. Define
```math
 L=q^2(3c-\tau(2h-3a)),\quad
 R=t-q^2+Lz,\quad J=3ct-\tau(2h-3a)q^2 .
```
Both $`L`$ and $`J`$ are integers. The cancellation of the quadratic
term in $`R=q^2(f_a(h-\tau z)-f_c(z))`$ gives
```math
 |R|\le q^2\left(\frac{c^2}{M^2}+
               \frac{5c}{M}\,11a\right)
       \le 56q^2ac/M .
```
Indeed $`f_a(r)-f_c(z)=(c^2-a^2)/M^2`$ and
$`|h-\tau z+r-3a|\le11a`$. Multiplying by $`3c-z`$ and using
$`z(3c-z)=1+c^2/M^2`$ gives
```math
 (3c-z)R=J-(t-q^2)z+Lc^2/M^2 .
```
Since $`|L|\le18q^2 c`$ and $`c\le M`$, it follows that
```math
 |J-(t-q^2)z|\le 186q^2 ac^2/M .
```
But $`q^2/(6c)\le |(t-q^2)z|\le 3q^2/(2c)\lt1/2`$.
The nearest integer is zero, so the distance to $`J`$ is at least
$`q^2/(6c)`$. Consequently
```math
 M\le1116ac^3\le2232\cdot122^3q^{10}\le10^{12}q^{11}.
```
This finishes the second assertion.
