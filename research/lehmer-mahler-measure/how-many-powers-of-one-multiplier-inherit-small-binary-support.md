# How many powers of one multiplier inherit small binary support?

Let $`x`$ have multiplicative order $`q`$ in a field. At any width $`n\ge1`$ write $`Y_n(x)`$ for the number of distinct subset sums of $`1,x,\ldots,x^{n-1}`$. Write $`Y=Y_n(x)`$. For every integer $`J\ge1`$, at least a constant times $`\min(q,J^2)`$ distinct powers $`y`$ of $`x`$ satisfy $`Y_n(y)\le Y^J`$. They can all be chosen to have order at least $`q/J`$. If $`q\ge J^2`$, at least a constant times $`J^2/\ln^2(2J)`$ of them have **the same order as $`x`$**. These conclusions hold for every prime in the prime-field setting and require no invertibility of the chosen denominators modulo $`q`$.

The order statistic is pointwise. Sort the supports of the generators of the order-$`q`$ subgroup as $`Y_{(1)}\le Y_{(2)}\le\cdots`$. If the full-order count above is at least $`t`$, then $`Y_{(t)}\le Y_{(1)}^J`$: apply the result at a minimizing generator. In particular, if at most $`M`$ generators per eligible exact order at each allowed prime satisfy $`Y_n\le p^\eta`$, every such generator has $`Y_n>p^{\eta/J}`$ once $`q\ge J^2`$. Here $`J`$ can be any integer greater than a sufficiently large absolute multiple of $`\sqrt{M+1}\ln(2M+2)`$. The identical exceptional primes suffice, including when their allowed number up to $`X`$ is specified separately for each exception exponent. The sharper count below can reduce $`J`$.

## A finite relation at the original width

If $`a,b`$ are positive integers and $`y^a=x^{\pm b}`$, split the original $`n`$ sites at $`y`$ into their residue classes modulo $`a`$. In each nonempty class the positions give, up to a nonzero scalar, a binary word at $`x^{\pm b}`$ of length at most $`1+\lfloor(n-1)/a\rfloor`$. Reversing a negative stride costs only a scalar. As a word at $`x`$ this occupies an interval of at most $`1+b(n-1)/a`$ sites. When $`b\le a`$ it fits in one width-$`n`$ interval. When $`b\ge a`$ the interval has length at most $`bn/a`$. Cutting each class into intervals of at most $`n`$ sites gives

```math
                    Y_n(y)\le Y^{\,a\lceil b/a\rceil}.                    \tag{1}
```

The count below is exact for the residues certified by (1) with budget $`J`$. Other powers can also have small support. Bounds for simultaneous slow growth at larger, prescribed strides involve a different prime-counting problem. [Weighted binary collisions on power strides](weighted-binary-collisions-on-power-strides-in-a-prime-cycle.md)

## Counting the exponents on the order cycle

Let $`\mathcal R_J^+(q)`$ be the set of residues $`r\bmod q`$ admitting $`ar\equiv b\pmod q`$ with $`1\le a\le J`$ and $`1\le b\le a\lfloor J/a\rfloor`$. The signed set $`\mathcal R_J(q)`$ also allows the negative of each such $`b`$. For every reduced fraction $`f=h/a`$ in $`[0,1)`$ of denominator $`a\le J`$, including $`0/1`$, put $`K_a=\lfloor J/a\rfloor`$. The positive set consists exactly of

```math
          \lfloor qf\rfloor+i\pmod q,\qquad 1\le i\le K_a .              \tag{2}
```

Indeed $`r`$ in (2) has $`0\lt ar-qh\le aK_a`$. Conversely choose an integer lift with $`qh/a=r-b/a`$ and translate $`h/a`$ modulo one. Reducing the fraction divides $`a,b`$ by the same factor and can only increase $`K_a`$. The signed set adds $`\lceil qf\rceil-i`$ for the same choices. In either set $`\gcd(q,r)`$ divides the nonzero $`b`$ of absolute value at most $`J`$, so $`x^r`$ has order at least $`q/J`$.

For $`J\ge2`$ the following thresholds guarantee the displayed cardinalities, and the largest excluded integer $`q`$ in either condition really can give fewer exponents:

```math
\begin{aligned}
 |\mathcal R_J^+(q)|&=J(J+1)/2 &&(q\ge J^2),
 \\|\mathcal R_J(q)|&=J(J+1) &&(q>\max\{J(J+1),2J(J-1)\}).
\end{aligned}                                                            \tag{3}
```

Distinct fractions of denominators $`a,a'`$ are separated on the circle by at least $`1/\mathrm{lcm}(a,a')`$. For the positive intervals $`(qf,qf+K_a]`$ the length of the earlier one is at most $`J/a`$, so $`q\ge J^2`$ separates them, including at a shared open endpoint. Their total number of integer sites is $`\sum_{a\le J}\varphi(a)\lfloor J/a\rfloor=\sum_{j\le J}j`$, since $`\sum_{a\mid j}\varphi(a)=j`$. At $`q=J^2-1`$, the last site for $`0/1`$ and the first for $`1/J`$ both equal $`J`$.

For signed intervals the needed separation is strictly greater than $`K_a+K_{a'}`$. When $`a=a'`$, multiplying that sum by the least common multiple costs at most $`2J`$. For distinct denominators above $`J/2`$ it costs at most $`2J(J-1)`$. When the smaller denominator is at most $`J/2`$, it costs at most $`J(a+a')\le3J^2/2\le2J(J-1)`$ for $`J\ge4`$. Directly the maximum for $`J=2,3`$ is $`6,12`$, respectively. Each signed interval has exactly $`2K_a`$ sites, omitting its center if that is an integer. At $`q=2J(J-1)`$ for $`J\ge3`$ the integer centers at $`1/J`$ and $`1/(J-1)`$ are two sites apart and share their midpoint. At $`J=2,q=6`$ the intervals at zero and one half overlap. For $`J=1`$ the positive set is just $`1\bmod q`$, and the signed set has two sites if $`q>2`$.

## Exact orders and saturation at smaller orders

Assume first $`q\ge J^2`$ and $`J`$ large. Consider prime denominators $`a\in[J/2,J]`$. If at least half divide $`q`$, each gives at least $`a-2`$ full-order exponents, all using only one block per class in (1). In fact $`r=(q/a)h+1`$ for $`1\le h<a`$ is coprime to $`q/a`$, and at most one of these $`h`$ can give $`a\mid r`$. If instead at least half the primes do not divide $`q`$, take any two such primes $`b<a`$ from the interval. There is a unique $`1\le h<a`$ with $`qh\equiv-b\pmod a`$. Then $`r=(qh+b)/a`$ is the first site in (2) and is coprime to $`q`$, since $`b`$ is. Distinct pairs give distinct fractions, hence distinct sites by (3). The prime number theorem gives the claimed $`\gg J^2/\ln^2(2J)`$ full-order sites. The exponent $`r=1`$ covers bounded $`J`$ after adjusting the constant.

Taking $`J'=\min(J,\lfloor\sqrt q\rfloor)`$ in (3) proves the $`\gg\min(q,J^2)`$ bound at all orders. There is a saturation statement as well. If $`q\le J`$, the positive set is the entire cycle by taking $`a=1`$. Suppose $`J<q\le J(J+1)/2`$. Then the signed set contains every $`r`$ with $`\gcd(r,q)\le J/2`$, in particular every generator for $`J\ge2`$. If the additive order of $`r\bmod q`$ exceeds $`J`$, the $`J+1`$ points $`0,r,\ldots,Jr`$ are distinct. Two consecutive points around the circle have a nonzero gap at most $`q/(J+1)\le J/2`$. Their indices yield $`ar\equiv\pm b`$ with $`1\le a\le J`$ and $`1\le b\le J/2`$. Otherwise put $`d=\gcd(r,q)`$ and invert $`r/d`$ modulo $`q/d\le J`$ to obtain $`ar\equiv d`$ with $`1\le a\le J`$. In both cases $`a\lfloor J/a\rfloor\ge J/2`$. The intermediate gcds can matter: at $`q=91,J=13,r=26`$, the only possible numerator magnitude is $`13`$, which would require $`a\mid13`$, and neither permitted denominator works.

Consequently, at any sequence of prime-field marks with $`\log_p Y_n(x)=\delta\to0`$, every choice of growing $`J`$ with $`J\delta\to0`$ propagates subpower support throughout these sets at the original width. If $`q\ge J^2`$, this includes $`\gg J^2/\ln^2(2J)`$ generators of the same subgroup. The argument alone gives no power-of-$`p`$ lower bound for $`Y_n(x)`$.

## The logarithmic cost of keeping the exact order

Write $`B_J(q)`$ for the number of residues in $`\mathcal R_J(q)`$ coprime to $`q`$. As $`J\to\infty`$ one has

```math
 \frac{J^2}{\ln J\,\ln\ln J}
 \ll \inf_{q\ge J^2} B_J(q)
 \ll \frac{J^2\ln\ln J}{\ln J}.                                      \tag{4}
```

The lower bound uses just the first positive site at each chosen fraction. In the order-statistic criterion this permits $`J`$ of order $`\sqrt{(M+1)\ln(2M+2)\ln\ln(10M+10)}`$ with a sufficiently large absolute factor.

Take $`L=(\ln J)^3`$. There are $`\gg J/\ln L`$ integers $`a\le J`$ with no prime divisor at most $`L`$, by the rough-number estimate. Removing multiples of prime squares above $`L`$ costs $`O(J/L)`$. Write each remaining $`a=dA`$, where $`d`$ contains precisely its prime factors dividing $`q`$, and let $`M_d`$ count the possible $`A`$. Retain the classes with $`M_d\ge cJ/(d\ln J\ln L)`$. For small absolute $`c`$ the discarded total is less than half by harmonic summation. In each retained class at most $`(J/d)^2\sum_{v>L}v^{-2}=o(M_d^2)`$ ordered pairs $`A,c'`$ share a prime. Thus $`\gg M_d^2`$ pairs have $`c'\le A`$ and are coprime. [Fan, estimates for rough numbers, introduction and (1.3)](https://doi.org/10.1016/j.jnt.2024.01.008)

Set $`a=dA`$, $`b=dc'`$ and $`Q=q/d`$. Since $`(A,q)=1`$, the congruence $`Qh\equiv-c'\pmod A`$ yields $`d`$ possible centers $`0\le h<dA`$. Each already has $`(h,A)=1`$ and $`r=(Qh+c')/A`$ is coprime to $`Q`$. At a prime $`\ell\mid d`$ at most two residue classes of the lift parameter in $`h=h_0+jA`$ can violate $`(h,d)=(r,d)=1`$. If $`\ell\mid Q`$ the second condition is automatic. Since every such $`\ell>L`$, the fraction deleted is at most $`2\ln J/(L\ln2)=o(1)`$. All the surviving $`h/a`$ are reduced. They give distinct first sites by (3), since $`a`$ determines $`d,A`$ and for a fixed $`h`$ the positive $`b\le a`$ is unique. Their total is $`\gg\sum_d dM_d^2`$. By Mertens' product estimate the sum of $`1/d`$ over these squarefree rough $`d`$ is at most $`\prod_{L<\ell\le J}(1+1/\ell)\ll\ln J/\ln L`$, with the product over primes. Cauchy–Schwarz gives the lower bound in (4).

For the upper bound put $`W=J^{1/(10\ln\ln J)}`$ and take $`q`$ to be a sufficiently high power of the product of all primes through $`W`$. Such an order occurs in prime fields by Dirichlet's theorem. For any denominator $`a=dA\le J`$ let $`d`$ contain its full prime powers from primes at most $`W`$. Thus $`d\mid q`$ and every prime through $`W`$ still divides $`q/d`$. In the equations for (2), any full-order $`r`$ forces $`d\mid b`$ and $`|b|/d`$ to have no prime factor at most $`W`$, since $`Ar=(q/d)h+b/d`$. For a given signed $`b/d`$ there are at most $`d`$ choices of $`h`$, by reduction modulo $`A`$. If $`A>1`$ then $`A>W`$, and the number of possible positive $`|b|/d\le A K_a`$ is $`O(AK_a/\ln W)`$ by the upper bound for rough numbers. This costs $`O(J/\ln W)`$ sites per denominator.

The denominators with $`A=1`$ have every prime factor at most $`W`$. Put $`s=1-1/\ln W`$. Their number is at most $`J^s\prod_{\ell\le W}(1-\ell^{-s})^{-1}\ll J^s(\ln W)^3\ll J/(\ln J)^3`$. The logarithm of the product is at most $`e\sum_{\ell\le W}1/\ell+O(1)`$, and $`J^s=J/(\ln J)^{10}`$. Each such denominator supplies at most $`2aK_a\le2J`$ sites. Summing proves (4). Its upper bound concerns the certified set of exponents in (2); additional powers can still have small binary support.

## Iteration and a test on fewer generators

A chain of power relations gives no additional terminal exponents at the same budget. Indeed, suppose $`y_0=x`$ and $`y_i^{a_i}=y_{i-1}^{\pm b_i}`$ with $`a_i,b_i\ge1`$. Put $`A=\prod_i a_i`$ and $`B=\prod_i b_i`$. Then $`y_k^A=x^{\pm B}`$, and

```math
       A\lceil B/A\rceil\le\prod_i a_i\lceil b_i/a_i\rceil.             \tag{5}
```

The product of the individual ceilings is an integer at least $`B/A`$. Thus the terminal powers in $`\langle x\rangle`$ certified by chains of budget at most $`J`$ are exactly $`\mathcal R_J(q)`$, even when intermediate multipliers lie outside the subgroup. Every exponent in this set already has a one-step certificate.

There is a test set that can be chosen from the order alone. Identify the generators with $`U_q=(\mathbb Z/q\mathbb Z)^\times`$ using any one generator, and put $`D=\mathcal R_J(q)\cap U_q`$. A set $`T\subseteq U_q`$ meeting every multiplicative translate of $`D`$ can be chosen with

```math
        \frac{\varphi(q)}{|D|}\le |T|\le
        \frac{\varphi(q)(1+\ln|D|)}{|D|}.                                \tag{6}
```

Select each residue independently with probability $`\ln|D|/|D|`$ and add one point per uncovered translate. The expected number of additions is at most $`\varphi(q)/|D|`$. The lower bound holds for every such test, since each point meets only $`|D|`$ of the translates indexed by $`U_q`$. Testing $`Y_n>p^\eta`$ on $`T`$ forces $`Y_n>p^{\eta/J}`$ on every generator: a violating generator would have its entire translated $`D`$ at or below $`p^\eta`$. By (4), when $`J\to\infty`$ and $`q\ge J^2`$, the proportion tested tends to zero uniformly. The lower bound in (6) concerns tests that use this propagation certificate.
